module

public import Lemmata.MatmulRank23.Ternary.FiveContradiction1

/-!
# The quotient by a direction of rank two (2 of 4)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

section

open Hyper

variable {K : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T H B : Family K} {P Q L : Lines K} {p x z q y r : V K}
    {g d : Set I}

/-- The identities on a block hyperplane paired with a shortened second input. -/
structure FyWindow {K : Type} [Field K] (a b c : I → M K) (w : Set I) (P : Lines K)
    (S B : Family K) : Prop where
  shape : Shape P S
  formula : Formula a b c
  scope : active a S ∩ active b B ⊆ w
  injective : readWidth b B w = finrank K B
  physical : byCols P ≤ hull c w
  seven : width c w = 7
  size : w.ncard = 10 ∨ w.ncard = 11
  short : w.ncard ≤ finrank K B + 5

namespace FyWindow

variable (h : FyWindow a b c w P S B)
include h

theorem identity : IdentityOn a b c w S B := by
  intro X hx Y hy Z
  rw [h.formula,dotProduct]
  let f := fun i => trace (a i * X) * trace (b i * Y) * trace (c i * Z)
  have he : ∑ i ∈ w.toFinset, f i = ∑ i, f i := by
    refine Fintype.sum_subset fun i hi => Set.mem_toFinset.mpr (h.scope ?_)
    obtain ⟨ha,hb⟩ := not_or.mp (mt mul_eq_zero.mpr (not_or.mp (mt mul_eq_zero.mpr hi)).1)
    exact ⟨⟨X,hx,ha⟩,Y,hy,hb⟩
  rw [← he,sum_subtype (p := (· ∈ w)) w.toFinset (fun i => Set.mem_toFinset) f]
  apply sum_congr rfl
  intro i _
  change trace (b i * Y) * (trace (a i * X) * trace (c i * Z)) =
    trace (a i * X) * trace (b i * Y) * trace (c i * Z)
  ring

abbrev code {K : Type} [Field K] (b : I → M K) (w : Set I) (B : Family K) := B.map (words b w)

theorem raw_size (C : Column a c w P S z p q) :
    finrank K (raw a c w P p q) = 1 ∧ finrank K (raw a c w (K ∙ p) p q) = 4 := by
  obtain ⟨h₁,h₂⟩ := C.raw_bound h.shape.plane h.physical
  rw [h.seven] at h₁ h₂
  omega

abbrev loss {K : Type} [Field K] (S B : Family K) (p : V K) :=
  B ⊓ byCols (normal (fiber S p))

theorem lower (C : Column a c w P S z p q) :
    2 * finrank K B + 4 ≤ finrank K (dom (multiplier a w z p q) (code b w B)) + w.ncard := by
  have he := dom_lower _ _ _ (C.raw_on h.identity)
  rwa [(h.raw_size C).2,Set.fintypeCard_eq_ncard,
    show finrank K (code b w B) = finrank K B from h.injective] at he

theorem upper (C : Column a c w P S z p q) :
    finrank K (Hyper.join (multiplier a w z p q) (dom (multiplier a w z p q) (code b w B))) +
      finrank K B + finrank K (extraProducts a c w P z p q) ≤ w.ncard + finrank K (loss S B p) := by
  obtain ⟨x,hx,hpx⟩ := pair_inside h.shape.plane.ge C.hp C.hp0
  have hd := C.represented_bound B x
  rw [value_ker hpx,C.apart.basis (h.shape.fiber_dim C.hp C.hp0) C.hq C.hz] at hd
  have hw : finrank K B ≤ finrank K (orthogonal a c w z p q) :=
    (show finrank K B = finrank K (code b w B) from h.injective.symm).le.trans
      (finrank_mono (C.orthogonal_ge h.identity))
  have hm := (finrank_mono (C.inside h.identity h.shape.block
    (x := x) (fun r _ => h.shape.lift C.hp hx hpx r))).trans (finrank_map_le _ _)
  unfold loss code
  omega

end FyWindow

variable {m : V K}

structure FyParallel {K : Type} [Field K] (a b c : I → M K) (w : Set I) (P : Lines K)
    (S B : Family K) (z p q x r y m : V K) : Prop extends FyWindow a b c w P S B where
  xy : Hyper.Parallel a c w P S z p q x r
  xz : Hyper.Parallel a c w P S z p q y m
  yz : Apart K x y
  first_loss : finrank K (FyWindow.loss S B p) = finrank K (FyWindow.loss S B x)
  last_loss : finrank K (FyWindow.loss S B p) = finrank K (FyWindow.loss S B y)

namespace FyWindow

variable (h : FyWindow a b c w P S B)
include h

theorem triple [Infinite K] (ha : w ⊆ active a S) (hz0 : z ≠ 0) (hz : ∀ p ∈ P, z ∈ fiber S p) :
    ∃ p q x r y m, FyParallel a b c w P S B z p q x r y m := by
  obtain ⟨p,hp,x,hx,hpx⟩ := some_pair h.shape.plane.ge
  let f (p) : Fin 10 := ⟨finrank K (loss S B p),
    by have hh := Submodule.finrank_le (loss S B p);rw [dimM] at hh;omega⟩
  obtain ⟨d,e,l,hde,hdl,hel,he,hl⟩ := three_colors fun t : K =>
    (colData a c w S z (p + t • x),f (p + t • x))
  have hd : p + d • x ∈ P := add_mem hp (smul_mem _ _ hx)
  obtain ⟨he,hfe⟩ := Prod.mk.inj he
  obtain ⟨hl,hfl⟩ := Prod.mk.inj hl
  have ha' := ha.trans (h.shape.common_active hd (add_mem hp (smul_mem _ e hx))
    (add_mem hp (smul_mem _ l hx)) (slope_apart hpx hde)
    (slope_apart hpx hdl) (slope_apart hpx hel) (congrArg Prod.fst he) (congrArg Prod.fst hl))
  obtain ⟨q,hq,hqz,hqp⟩ := h.shape.full_row hd (slope_apart hpx hde).1
    (hz _ hd) hz0 ha'
  have hh {t} (ht : d ≠ t)
      (hf : colData a c w S z (p + d • x) = colData a c w S z (p + t • x)) :
      ∃ r, Hyper.Parallel a c w P S z (p + d • x) q (p + t • x) r := by
    have hu := hf
    simp only [colData,Prod.mk.injEq] at hf
    have ht' : p + t • x ∈ P := add_mem hp (smul_mem _ _ hx)
    have hpt := slope_apart hpx ht
    obtain ⟨r,hr,hrz,hrx⟩ := h.shape.full_row ht' hpt.ne (hz _ ht') hz0 (hf.1 ▸ ha')
    have hg (u : Set I) : byCols (K ∙ (p + d • x)) ≤ hull c u ↔
        byCols (K ∙ (p + t • x)) ≤ hull c u := Set.ext_iff.mp hf.2.1 u
    have h' (u : Set I) (ht : byCols (K ∙ (p + d • x)) ≤ hull c u) : byCols P ≤ hull c u := by
      rw [← hpt.basis h.shape.plane hd ht',cols_sup]
      exact sup_le ht ((hg u).mp ht)
    have h₁ : Column a c w P S z (p + d • x) q :=
      ⟨hd,hpt.1,hz _ hd,hq,hqz,hqp,fun _ _ => h' _⟩
    have h₂ : Column a c w P S z (p + t • x) r :=
      ⟨ht',hpt.ne,hz _ ht',hr,hrz,hrx,fun u _ ht => h' u ((hg u).mpr ht)⟩
    refine ⟨r,h₁,h₂,hpt,hz,hf.2.2.1,fun i j => ?_⟩
    rw [← h₁.partition h.shape,← h₂.partition h.shape,hu]
  obtain ⟨r,hr⟩ := hh hde he
  obtain ⟨m,hm⟩ := hh hdl hl
  exact ⟨_,_,_,_,_,_,h,hr,hm,slope_apart hpx hel,congrArg Fin.val hfe,congrArg Fin.val hfl⟩

end FyWindow

omit [Fintype I] in
theorem fy_section_small (C : Column a c w P S z p q) (H : Shape P S)
    (ht : t ⊆ w) {l : K} (hl : l ≠ 0)
    (hc : ∀ i : w, i.val ∈ t → multiplier a w z p q i = l) :
    sectionAt S p ≤ ((rectangle P (K ∙ z)).map (words a t)).comap (words a t) := by
  intro X hx
  obtain ⟨u,hu,rfl⟩ := at_iff.mp hx
  obtain ⟨d,e,rfl⟩ := C.apart.expand (H.fiber_dim C.hp C.hp0) C.hq C.hz hu
  refine ⟨(d * l⁻¹ + e) • dy p z,
    smul_mem _ _ (dy_rect C.hp (mem_span_singleton_self _)),?_⟩
  rw [map_smul]
  funext i
  let j : w := ⟨i.val,ht i.property⟩
  have he : exteriorFan a w p z j = l * exteriorFan a w p q j := by
    rw [← hc j i.property,multiplier,ratio_apply,Pi.mul_apply,Pi.inv_apply,
      mul_comm _ (exteriorFan a w p z j),mul_assoc,inv_mul_cancel₀ (C.full _),mul_one]
  change (d * l⁻¹ + e) * exteriorFan a w p z j = exteriorFan a w p (d • q + e • z) j
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,he,add_mul,mul_assoc d,inv_mul_cancel_left₀ hl]

namespace FyParallel

variable (h : FyParallel a b c w P S B z p q x r y m)
include h

theorem low (ht : t ⊆ w) (hc : ∀ i j : w, i.val ∈ t → j.val ∈ t →
    multiplier a w z p q i = multiplier a w z p q j)
    (hv : (t ∩ seen a (dy p z)).Nonempty) : readWidth a S t ≤ 2 := by
  obtain ⟨i,hi,hi'⟩ := hv
  let j : w := ⟨i,ht hi⟩
  have he (k : w) (hk : k.val ∈ t) := hc k j hk hi
  have h₀ : S.map (words a t) ≤ (rectangle P (K ∙ z)).map (words a t) :=
    map_le_iff_le_comap.mpr (h.shape.section_span h.xy.first.hp h.xy.second.hp h.xz.second.hp
      h.xy.apart h.xz.apart h.yz
      (fy_section_small h.xy.first h.shape ht ((h.xy.first.nonzero j).mpr hi') he)
      (fy_section_small h.xy.second h.shape ht ((h.xy.second.nonzero j).mpr
        (h.xy.supp ▸ hi')) (fun k hk => (h.xy.groups k j).mp (he k hk)))
      (fy_section_small h.xz.second h.shape ht ((h.xz.second.nonzero j).mpr
        (h.xz.supp ▸ hi')) (fun k hk => (h.xz.groups k j).mp (he k hk))))
  refine (finrank_mono h₀).trans ((finrank_map_le _ _).trans ?_)
  rw [rect_dim h.shape.plane,finrank_span_singleton h.xy.first.apart.ne]

theorem top (ht : t ⊆ (seen a (dy p z))ᶜ) : rectangle P (K ∙ z) ≤ perp (hull a t) := by
  refine rect_le h.shape.plane fun v hv u hu => mem_perp_hull.mpr ?_
  obtain ⟨l,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨d,e,rfl⟩ := h.xy.apart.expand h.shape.plane h.xy.first.hp h.xy.second.hp hv
  intro i hi
  have hp : trace (a i * dy p z) = 0 := not_not.mp (ht hi)
  have hx : trace (a i * dy x z) = 0 := not_not.mp (show i ∉ seen a (dy x z) by
    rw [← h.xy.supp];exact ht hi)
  unfold dy at *
  rw [vecMulVec_smul,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,
    Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
    trace_add,trace_smul,trace_smul,hp,hx,smul_zero,smul_zero,zero_add,smul_zero]

theorem charge (hg : g ⊆ w) (hr : 3 ≤ readWidth a S g)
    (ht : (g ∩ seen a (dy p z)).Nonempty)
    (hz : Z ∈ perp (byCols P)) (hh : g ⊆ seen c Z) :
    2 ≤ finrank K (extraProducts a c w P z p q) := by
  let R := raw a c w P p q
  let f := multiplier a w z p q
  have hd : finrank K R = 1 := (h.toFyWindow.raw_size h.xy.first).1
  by_contra! hsmall
  have hs : Stable f R := join_stable.mp (Submodule.eq_of_le_of_finrank_le
    (show R ≤ Hyper.join f R from le_sup_left) (hd.ge.trans' (Nat.le_of_lt_succ hsmall))).symm
  let v := exteriorFan a w p q * words c w Z
  have hv : v ∈ R := ⟨_,⟨Z,hz,rfl⟩,rfl⟩
  have vi (i : w) (hi : i.val ∈ g) : v i ≠ 0 := mul_ne_zero (h.xy.first.full i) (hh hi)
  obtain ⟨i,hi⟩ := id ht
  have hn : v ≠ 0 := fun he => vi ⟨i,hg hi.1⟩ hi.1 (congrFun he _)
  have he : K ∙ v = R := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hv) ((finrank_span_singleton hn).trans hd.symm)
  obtain ⟨d,hd'⟩ := mem_span_singleton.mp (he.ge (hs _ hv))
  have hl (j : w) (hj : j.val ∈ g) : f j = d :=
    mul_right_cancel₀ (vi j hj) (congrFun hd'.symm j)
  have := h.low hg (fun i j hi hj => (hl i hi).trans (hl j hj).symm) ht
  omega

end FyParallel

section

open FyWindow

theorem fy_sections (h : Apart K p x) :
    finrank K (sectionAt B p ⊔ sectionAt B x : Family K) =
      finrank K (sectionAt B p) + finrank K (sectionAt B x) := by
  have hh : sectionAt B p ⊓ sectionAt B x = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro X ⟨hp,hx⟩
    obtain ⟨v,hv,rfl⟩ := at_iff.mp hx
    by_cases hn : v = 0
    · simp [hn,dy]
    exact (h.2 ((dy_cols_iff hn).mp hp.2)).elim
  have := finrank_sup_add_finrank_inf_eq (sectionAt B p) (sectionAt B x)
  rwa [hh,finrank_bot,add_zero] at this

theorem fy_third_fiber (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P)
    (hy : y ∈ P) (hpx : Apart K p x) (hpy : Apart K p y)
    (hl : sectionAt B y ≤ sectionAt B p ⊔ sectionAt B x) :
    fiber B y ≤ fiber B x := by
  intro u hu
  obtain ⟨v,hv⟩ := tangent_in hP hp hx hy hpx hpy le_sup_right hl (mem_sup_right hu)
  obtain ⟨Y,hY,Z,hZ,he⟩ := mem_sup.mp hv
  obtain ⟨r,hr,rfl⟩ := at_iff.mp hY
  obtain ⟨s,hs,rfl⟩ := at_iff.mp hZ
  have hh : dy x (s-u) + dy p r = dy p v := by
    rw [show dy x (s-u) = dy x s - dy x u from (fan x).map_sub _ _,
      sub_add_eq_add_sub,add_comm (dy x s),he,add_sub_cancel_left]
  rwa [← sub_eq_zero.mp (dy_cancel hpx hh).1]

theorem fy_top_le (hp : p ∈ P) : sectionAt B p ≤ B ⊓ byCols P :=
  inf_le_inf_left _ (cols_sub ((span_singleton_le_iff_mem _ _).mpr hp))

theorem fy_top_square (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P)
    (hy : y ∈ P) (hpx : Apart K p x) (hpy : Apart K p y) (hxy : Apart K x y)
    (hl : finrank K (B ⊓ byCols P : Family K) ≤ 4)
    (hd : finrank K (sectionAt B p) = finrank K (sectionAt B x))
    (he : finrank K (sectionAt B p) = finrank K (sectionAt B y))
    (h₂ : 2 ≤ finrank K (sectionAt B p)) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ rectangle P Q = B ⊓ byCols P := by
  have hh := sup_le (fy_top_le (B := B) hp) (fy_top_le hx)
  have := finrank_mono hh;rw [fy_sections hpx] at this
  have hv := Submodule.eq_of_le_of_finrank_le hh (by rw [fy_sections hpx];omega)
  have hy' := (fy_top_le hy).trans hv.ge
  have hq : finrank K (fiber B y) = 2 := by rw [← fiber_dim B hpy.ne];omega
  have hs := fiber_square hP hp hx hpx
    (fy_third_fiber hP hx hp hy hpx.symm hxy (by rw [sup_comm];exact hy'))
    (fy_third_fiber hP hp hx hy hpx hpy hy')
  exact ⟨_,hq,Submodule.eq_of_le_of_finrank_le (le_inf hs inf_le_left)
    (by rw [rect_dim hP,hq];exact hl)⟩

end

namespace FyParallel

variable (h : FyParallel a b c w P S B z p q x r y m)
include h

open FyWindow

theorem point {p q : V K} (G : Column a c w P S z p q) :
    ∃ d ∈ normal (K ∙ z), d ≠ 0 ∧ K ∙ d = normal (fiber S p) := by
  have he := normal_line (h.shape.fiber_dim G.hp G.hp0)
  obtain ⟨d,hd,hd'⟩ := nonzero_of_dim he.ge
  exact ⟨d,normal_mem.mpr (fun _ hx => normal_mem.mp hd _
    ((span_singleton_le_iff_mem _ _).mpr G.hz hx)),hd',
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hd)
      ((finrank_span_singleton hd').trans he.symm)⟩

theorem different {p x u v : V K} (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x)
    (hu : K ∙ u = normal (fiber S p)) (hv : K ∙ v = normal (fiber S x)) (h₀ : u ≠ 0) :
    Apart K u v := by
  refine ⟨h₀,fun he => ?_⟩
  have hs : K ∙ u ⊔ K ∙ v = K ∙ u := sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr he)
  have he' := h.shape.common_axis hp hx hpx h.xy.axis h.xy.first.apart.ne
  rw [← hu,← hv,hs] at he'
  have := plane_normal (finrank_span_singleton h.xy.first.apart.ne)
  rw [← he',finrank_span_singleton h₀] at this;omega

theorem loss_bound (ha : finrank K (B ⊓ topInput z : Family K) < finrank K B)
    (hs : w.ncard = 10 → ∀ Q : Lines K, finrank K Q = 2 →
      rectangle (normal (K ∙ z)) Q ≠ B ⊓ topInput z) :
    2 * finrank K (loss S B p) < finrank K B ∧
    (w.ncard = 10 → finrank K (B ⊓ topInput z : Family K) ≤ 4 → finrank K (loss S B p) ≤ 1) := by
  obtain ⟨u,hu,hu',eu⟩ := h.point h.xy.first
  obtain ⟨v,hv,hv',ev⟩ := h.point h.xy.second
  obtain ⟨t,ht,ht',et⟩ := h.point h.xz.second
  have he := h.different h.xy.first.hp h.xy.second.hp h.xy.apart eu ev hu'
  have he' := h.different h.xy.first.hp h.xz.second.hp h.xz.apart eu et hu'
  have he'' := h.different h.xy.second.hp h.xz.second.hp h.yz ev et hv'
  have hd := h.first_loss
  have hk := h.last_loss
  rw [loss,loss,← eu,← ev] at hd
  rw [loss,loss,← eu,← et] at hk
  rw [loss,← eu]
  constructor
  · have hh := finrank_mono (sup_le (fy_top_le (B := B) hu) (fy_top_le hv))
    rw [fy_sections he,← hd] at hh
    exact lt_of_le_of_lt (by rw [two_mul]) (lt_of_le_of_lt hh ha)
  intro hn hl
  by_contra! h₂
  obtain ⟨Q,hq,h₀⟩ := fy_top_square (plane_normal (finrank_span_singleton h.xy.first.apart.ne))
    hu hv ht he he' he'' hl hd hk h₂
  exact hs hn Q hq h₀

theorem stable (hg : g ⊆ w) (hr : 3 ≤ readWidth a S g)
    (ht : (g ∩ seen a (dy p z)).Nonempty)
    (hz : Z ∈ perp (byCols P)) (hh : g ⊆ seen c Z)
    (ha : finrank K (B ⊓ topInput z : Family K) < finrank K B)
    (hs : w.ncard = 10 → ∀ Q : Lines K, finrank K Q = 2 →
      rectangle (normal (K ∙ z)) Q ≠ B ⊓ topInput z) :
    let f := multiplier a w z p q
    let D := dom f (code b w B)
    Stable f D ∧ w.ncard = finrank K D + 6 := by
  let f := multiplier a w z p q
  let D := dom f (code b w B)
  have he : D ≤ Hyper.join f D := le_sup_left
  have := finrank_mono he
  have := h.charge hg hr ht hz hh
  have h₁ : 2 * finrank K B + 4 ≤ finrank K D + w.ncard := h.toFyWindow.lower h.xy.first
  have h₂ : finrank K (Hyper.join f D) + finrank K B + finrank K (extraProducts a c w P z p q)
      ≤ w.ncard + finrank K (loss S B p) := h.toFyWindow.upper h.xy.first
  have := h.size;have := h.short
  obtain ⟨hl,hs'⟩ := h.loss_bound ha hs
  have hs₀ : finrank K (loss S B p) ≤ 3 :=
    (finrank_mono (show loss S B p ≤ byCols (normal (fiber S p)) from inf_le_right)).trans
      (by rw [cols_dim,normal_line (h.shape.fiber_dim h.xy.first.hp h.xy.first.hp0)])
  have h₀ : finrank K (loss S B p) ≤ 2 := by omega
  have hs₁ : w.ncard = 10 → finrank K (loss S B p) ≤ 1 := fun hn => hs' hn (by omega)
  change Stable f D ∧ w.ncard = finrank K D + 6
  exact ⟨join_stable.mp (Submodule.eq_of_le_of_finrank_le he (by omega)).symm,by omega⟩

end FyParallel

theorem fy_finrank_sum {J E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (M : J → Submodule K E) (D : Finset J) :
    finrank K (⨆ i ∈ D, M i : Submodule K E) ≤ ∑ i ∈ D, finrank K (M i) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    rw [sum_insert hi,show (⨆ j ∈ insert i d, M j) = M i ⊔ ⨆ j ∈ d, M j by simp [iSup_or,iSup_sup_eq]]
    exact (dim_join _ _).trans (Nat.add_le_add_left ih _)

/-- Subset with a specified value of the column multiplier. -/
def fyLevel {K : Type} (f : w → K) (l : K) : Set I :=
  {i | ∃ hi : i ∈ w, f ⟨i,hi⟩ = l}

theorem fy_stable_dim (f : w → K) (D : Space K w) (hs : Stable f D)
    (he : D ≤ FyWindow.code b w B) (d : Set I) (hd : fyLevel f 0 ⊆ d)
    (T : Finset (Set I)) (ht : ∀ l ≠ 0, fyLevel f l ∈ T) :
    let M := fun t => B ⊓ perp (hull b (w \ t))
    finrank K D ≤ finrank K (M d) + ∑ t ∈ T, finrank K (M t) := by
  let M := fun t => B ⊓ perp (hull b (w \ t))
  let R := M d ⊔ ⨆ t ∈ T, M t
  have hh : D ≤ R.map (words b w) := by
    refine hs.lift ?_
    intro v hv l hl
    obtain ⟨Y,hy,rfl⟩ := he hv
    have hu : Y ∈ M (fyLevel f l) := by
      refine ⟨hy,mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_⟩
      exact hi.2 ⟨hi.1,mul_right_cancel₀ hn (congrFun hl ⟨i,hi.1⟩)⟩
    refine ⟨Y,?_,rfl⟩
    by_cases h0 : l = 0
    · subst l
      exact mem_sup_left ⟨hy,perp_anti (hull_mono b (Set.sdiff_subset_sdiff_right hd)) hu.2⟩
    exact mem_sup_right ((le_iSup₂ (f := fun t _ => M t) _ (ht l h0)) hu)
  exact ((finrank_mono hh).trans (finrank_map_le _ _)).trans
    ((dim_join _ _).trans (Nat.add_le_add_left (fy_finrank_sum M T) _))

namespace FyParallel

variable (h : FyParallel a b c w P S B z p q x r y m)
include h

theorem axis_iff : active a (rectangle P (K ∙ z)) = seen a (dy p z) := by
  refine Set.Subset.antisymm ?_
    (seen_active a (dy_rect h.xy.first.hp (mem_span_singleton_self _)))
  rintro i ⟨X,hx,hX⟩
  exact by_contra fun hn => hX (mem_perp_hull.mp
    (h.top (Set.singleton_subset_iff.mpr hn) hx) _ rfl)

theorem split (hg : g ⊆ w) (hr : 3 ≤ readWidth a S g)
    (ht : (g ∩ active a (rectangle P (K ∙ z))).Nonempty)
    (hz : Z ∈ perp (byCols P)) (hh : g ⊆ seen c Z)
    (ha : finrank K (B ⊓ topInput z : Family K) < finrank K B)
    (hs : w.ncard = 10 → ∀ Q : Lines K, finrank K Q = 2 →
      rectangle (normal (K ∙ z)) Q ≠ B ⊓ topInput z) :
    let M := fun t => B ⊓ perp (hull b (w \ t))
    let J := active a (rectangle P (K ∙ z))
    ∃ T : Finset (Set I), (∀ t ∈ T, t ⊆ w ∩ J ∧ readWidth a S t ≤ 2) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u) ∧
      w.ncard ≤ finrank K (M (w \ J)) + (∑ t ∈ T, finrank K (M t)) + 6 := by
  rw [h.axis_iff] at ht
  let f := multiplier a w z p q
  let T := Finset.univ.filter (fun t => ∃ l : K, l ≠ 0 ∧ fyLevel f l = t)
  obtain ⟨hst,hd⟩ := h.stable hg hr ht hz hh ha hs
  rw [h.axis_iff]
  refine ⟨T,?_,?_,?_⟩
  · intro t hT
    obtain ⟨l,hl,rfl⟩ := (mem_filter.mp hT).2
    have hu : fyLevel f l ⊆ w ∩ seen a (dy p z) := by
      rintro i ⟨hi,he⟩
      exact ⟨hi,(h.xy.first.nonzero ⟨i,hi⟩).mp (fun h₀ => hl (he.symm.trans h₀))⟩
    refine ⟨hu,?_⟩
    rcases (fyLevel f l).eq_empty_or_nonempty with h₀|⟨i,hi⟩
    · exact (read_le _ _ _).trans (by rw [h₀,Set.ncard_empty];decide)
    refine h.low (hu.trans Set.inter_subset_left) ?_ ⟨i,hi,(hu hi).2⟩
    rintro i j ⟨_,hi⟩ ⟨_,hj⟩
    exact hi.trans hj.symm
  · intro t ht u hu hne
    obtain ⟨l,_,rfl⟩ := (mem_filter.mp ht).2
    obtain ⟨r,_,rfl⟩ := (mem_filter.mp hu).2
    refine Set.disjoint_left.mpr ?_
    rintro i ⟨_,hi⟩ ⟨_,hj⟩
    exact hne (congrArg (fyLevel f) (hi.symm.trans hj))
  rw [hd]
  apply Nat.add_le_add_right
  refine fy_stable_dim f _ hst inf_le_left _ ?_ T ?_
  · rintro i ⟨hi,he⟩
    exact ⟨hi,fun hh => (h.xy.first.nonzero ⟨i,hi⟩).mpr hh he⟩
  exact fun l hl => mem_filter.mpr ⟨mem_univ _,l,hl,rfl⟩

end FyParallel

variable {E : Type} [Field E] (f : K →+* E)

omit [Fintype I] in
theorem fy_up_read (a : I → M K) (S : Family K) (t : Set I) :
    readWidth (upList f a) (spread f S) t = readWidth a S t := by
  have hh := read_sum (upList f a) (spread f S) t
  rw [up_hull,← spread_ann,← spread_inf,spread_dim,spread_dim] at hh
  exact Nat.add_right_cancel (hh.trans (read_sum a S t).symm)

omit [Fintype I] in
theorem fy_up_seen (a : I → M K) (Z : M K) :
    seen (upList f a) (up f Z) = seen a Z := by
  ext i
  change trace (up f (a i) * up f Z) ≠ 0 ↔ trace (a i * Z) ≠ 0
  rw [← up_mul,up_trace,Ne,map_eq_zero]

theorem fy_up_nonzero (hz : z ≠ 0) : upVec f z ≠ 0 := by
  intro hn
  exact hz (funext fun i => (map_eq_zero f).mp (congrFun hn i))

theorem fy_up_line (hz : z ≠ 0) : grow f (K ∙ z) = E ∙ upVec f z := by
  refine (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
    ((grow_le f).mp (le_refl (grow f (K ∙ z))) _ (mem_span_singleton_self _))) ?_).symm
  rw [finrank_span_singleton (fy_up_nonzero f hz),grow_dim,finrank_span_singleton hz]

theorem fy_up_top (hz : z ≠ 0) : spread f (topInput z) = topInput (upVec f z) := by
  rw [topInput,← perp_rows,spread_ann,spread_rows,fy_up_line f hz,perp_rows]

theorem fy_down_square (hp : finrank K P = 2) (hb : B ≤ byCols P)
    {P' Q' : Lines E} (hp' : finrank E P' = 2) (hq : finrank E Q' = 2)
    (he : rectangle P' Q' = spread f B) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ rectangle P Q = B := by
  have hd : finrank K B = 4 := by rw [← spread_dim f,← he,rect_dim hp',hq]
  let Q : Lines K := {
    carrier := {u | upVec f u ∈ Q'}
    zero_mem' := by
      change upVec f 0 ∈ Q'
      rw [show upVec f 0 = 0 by ext i;exact map_zero f];exact zero_mem _
    add_mem' := by
      intro u v hu hv
      change upVec f (u+v) ∈ Q'
      rw [show upVec f (u+v) = upVec f u + upVec f v by ext i;exact map_add f _ _]
      exact add_mem hu hv
    smul_mem' := by
      intro l u hu
      change upVec f (l • u) ∈ Q'
      rw [show upVec f (l • u) = (f l) • upVec f u by ext i;exact map_mul f _ _]
      exact smul_mem _ _ hu }
  have hu : grow f Q ≤ Q' := (grow_le _).mpr (fun _ hu => hu)
  have hc : B ≤ byRows Q := by
    intro X hx i
    have hh := he.ge (in_spread f hx)
    exact hh.2 i
  have hm := finrank_mono hu;rw [grow_dim,hq] at hm
  have hl := finrank_mono (show B ≤ rectangle P Q from le_inf hb hc)
  rw [hd,rect_dim hp] at hl
  exact ⟨Q,by omega,(Submodule.eq_of_le_of_finrank_le (le_inf hb hc)
    (by rw [rect_dim hp,hd];omega)).symm⟩

theorem FyWindow.extend (h : FyWindow a b c w P S B) :
    FyWindow (upList f a) (upList f b) (upList f c) w (grow f P) (spread f S) (spread f B) := by
  refine ⟨h.shape.extend f,h.formula.baseChange f,?_,?_,?_,?_,h.size,?_⟩
  · rw [active_up,active_up];exact h.scope
  · rw [fy_up_read,spread_dim];exact h.injective
  · rw [← spread_cols,up_hull];exact spread_mono f h.physical
  · rw [up_width];exact h.seven
  rw [spread_dim];exact h.short

namespace FyWindow

variable (h : FyWindow a b c w P S B)
include h f

theorem over [Infinite E] (hw : w ⊆ active a S)
    (hz0 : z ≠ 0) (hax : rectangle P (K ∙ z) ≤ S)
    (hg : g ⊆ w) (hr : 3 ≤ readWidth a S g)
    (ht : (g ∩ active a (rectangle P (K ∙ z))).Nonempty)
    (hz : Z ∈ perp (byCols P)) (hh : g ⊆ seen c Z)
    (ha : finrank K (B ⊓ topInput z : Family K) < finrank K B)
    (hs : w.ncard = 10 → ∀ Q : Lines K, finrank K Q = 2 →
      rectangle (normal (K ∙ z)) Q ≠ B ⊓ topInput z) :
    let M := fun t => B ⊓ perp (hull b (w \ t))
    let J := active a (rectangle P (K ∙ z))
    ∃ T : Finset (Set I), (∀ t ∈ T, t ⊆ w ∩ J ∧ readWidth a S t ≤ 2) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint t u) ∧
      w.ncard ≤ finrank K (M (w \ J)) + (∑ t ∈ T, finrank K (M t)) + 6 := by
  have ha' := spread_mono f hax
  rw [spread_rectangle,fy_up_line f hz0] at ha'
  have hu := fy_up_nonzero f hz0
  obtain ⟨p,q,x,r,y,m,H⟩ := (h.extend f).triple (by rw [active_up];exact hw) hu
    (fun p hp => ha' (dy_rect hp (mem_span_singleton_self _)))
  have he := H.split hg (by rw [fy_up_read];exact hr)
    (by rw [← fy_up_line f hz0,← spread_rectangle,active_up];exact ht)
    (Z := up f Z) (by rw [← spread_cols,← spread_ann];exact in_spread f hz)
    (by rw [fy_up_seen];exact hh)
    (by rw [← fy_up_top f hz0,← spread_inf,spread_dim,spread_dim];exact ha) (by
      intro hn Q hq hQ
      rw [← fy_up_top f hz0,← spread_inf] at hQ
      obtain ⟨Q',hq',he'⟩ := fy_down_square f (plane_normal (finrank_span_singleton hz0))
        inf_le_right (plane_normal (finrank_span_singleton hu)) hq hQ
      exact hs hn Q' hq' he')
  have hh (t) :
      finrank E (spread f B ⊓ perp (hull (upList f b) (w \ t)) : Family E) =
      finrank K (B ⊓ perp (hull b (w \ t)) : Family K) := by
    rw [up_hull,← spread_ann,← spread_inf,spread_dim]
  obtain ⟨T,ht',hd,hs'⟩ := he
  rw [← fy_up_line f hz0,← spread_rectangle,active_up] at ht' hs'
  simp only [fy_up_read] at ht'
  simp only [hh] at hs'
  exact ⟨T,ht',hd,hs'⟩

end FyWindow

end

open Hyper High FiveOuter

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyWide

variable (h : FyWide a b c s P S T u g w)
include h

theorem inside_space : byCols P ≤ hull c w := by
  obtain ⟨Z,hz,hz',he,_⟩ := h.outer
  have hh : hull c w ⊔ byCols P < hull c s := by
    refine lt_of_le_not_ge (sup_le (hull_mono c h.sub_w) h.physical) (fun hn => ?_)
    have ht : Z ∈ perp (hull c w) := mem_perp_hull.mpr fun i hi => by_contra fun hx =>
      (he.le (by rw [mask_seen];exact ⟨h.sub_w hi,hx⟩)).2 hi
    have hu := h.lower Z hz hz'
    have hw : seen (maskList c s) Z = ∅ := by
      rw [mask_seen]
      refine Set.eq_empty_of_forall_notMem fun i hi => hi.2 ?_
      obtain ⟨X,hx,Y,hy,hxy⟩ := mem_sup.mp (hn (mem_hull c hi.1))
      rw [← hxy,Matrix.add_mul,trace_add,mem_perp'.mp ht _ hx,
        mem_perp'.mp (h.pencil hz) _ hy,zero_add]
    rw [wt,hw,Set.ncard_empty] at hu;omega
  have he' := finrank_lt_finrank_of_lt hh
  rw [← width,h.eight] at he'
  have hu : hull c w = hull c w ⊔ byCols P := Submodule.eq_of_le_of_finrank_le le_sup_left
    (by rw [← width,h.width_c];omega)
  exact (le_sup_right (a := hull c w)).trans hu.ge

theorem window : FyWindow a b c w P S (focus b s w) := by
  have ht := h.numbers
  refine ⟨h.shape,h.formula,fun i hi => (focus_scope b s w hi.2).resolve_left
    (fun hn => hn (h.scope hi.1)),?_,h.inside_space,h.width_c,by omega,h.shortening (.refl _)⟩
  have h₀ : focus b s ∅ = ⊥ := by
    unfold focus;rw [Set.sdiff_empty]
    have := dim_perp_hull b s
    exact Submodule.finrank_eq_zero.mp (by have := h.wide;omega)
  have he := fy_focus_read (b := b) (s := s) (Set.empty_subset w)
  rw [h₀,finrank_bot,Set.sdiff_empty,add_zero] at he
  exact le_antisymm (finrank_map_le _ _) he

theorem axis_hit (hl : finrank F₃ L = 1) (ha : rectangle P L ≤ S) :
    (g ∩ active a (rectangle P L)).Nonempty := by
  by_contra hn
  have hh : rectangle P L ≤ omitOn a S g :=
    le_inf ha (fun _ hx => mem_perp_hull.mpr fun i hi => by_contra fun hp =>
      hn ⟨_,hi,_,hx,hp⟩)
  have he := finrank_mono hh;rw [rect_dim h.plane,hl] at he
  have hu : readWidth a S g + finrank F₃ (omitOn a S g) = 5 := (read_sum _ _ _).trans h.dim
  have hk : finrank F₃ (relations a c S T s) = 6 := by
    have := h.numbers
    by_contra h'
    have h₇ := h.at_seven;have h₈ := h.at_eight
    omega
  have hd := h.mixed hk
  have hv := Submodule.eq_of_le_of_finrank_le hh
    (by rw [rect_dim h.plane,hl];have := h.numbers;omega)
  have hm := finrank_mono (right_min.mpr (show omitOn a S g ≤ byRows L from
    hv.ge.trans inf_le_right))
  change finrank F₃ (rightDirs (omitOn a S g) : Lines F₃) ≤ finrank F₃ L at hm
  omega

theorem no_square (hn : w.ncard = 10) (Q : Lines F₃) (hq : finrank F₃ Q = 2)
    (hL : finrank F₃ L = 2) : ¬ rectangle L Q ≤ focus b s w := by
  intro hh
  have he := (active_mono b hh).trans (focus_scope _ _ _)
  have := h.caps.square16 h.min h.formula.cycle h.count hL hq rfl
  have := Set.ncard_mono he;have := Set.ncard_union_le sᶜ w;have := h.inside;omega

theorem tiled (hz : z ≠ 0) (ha : rectangle P (F₃ ∙ z) ≤ S) :
    let J := active a (rectangle P (F₃ ∙ z))
    ∃ C : Finset (Set I), (∀ t ∈ C, t ⊆ w ∩ J ∧ readWidth a S t ≤ 2) ∧
      (∀ t ∈ C, ∀ u ∈ C, t ≠ u → Disjoint t u) ∧
      w.ncard ≤ finrank F₃ (focus b s (w \ J)) + (∑ t ∈ C, finrank F₃ (focus b s t)) + 6 := by
  have hh : focus b s w ⊓ topInput z < focus b s w := by
    refine lt_of_le_not_ge inf_le_left (fun hn => ?_)
    have hm := finrank_mono (left_min.mpr (hn.trans inf_le_right))
    rw [h.both.1,finrank_top,dimV,plane_normal (finrank_span_singleton hz)] at hm
    omega
  obtain ⟨Z,hZ,hg⟩ := h.covers
  obtain ⟨C,hC,hd,h₀⟩ := h.window.over (extension F₃)
    (by rw [h.shape_full h.shape];exact h.sub_w) hz ha (Set.subset_union_left.trans h.decompose.ge)
    (by have := h.numbers;omega) (h.axis_hit (finrank_span_singleton hz) ha)
    hZ hg (finrank_lt_finrank_of_lt hh) (fun hn Q hq he =>
      h.no_square hn Q hq (plane_normal (finrank_span_singleton hz)) (he.le.trans inf_le_left))
  refine ⟨C,hC,hd,h₀.trans ?_⟩
  apply Nat.add_le_add_right
  exact Nat.add_le_add (finrank_mono (fy_focus_cut Set.sdiff_subset))
    (Finset.sum_le_sum (fun t ht => finrank_mono (fy_focus_cut
      ((hC t ht).1.trans Set.inter_subset_left))))

end FyWide

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem top_four (ht : t ⊆ s) (h₄ : t.ncard ≤ 4) (hd : 2 ≤ finrank F₃ (focus b s t)) :
    t ⊆ s \ u := by
  obtain ⟨_,he,_,_⟩ := h.split_four ht h₄ hd
  let V := focus b s t
  have hp := focus_scope b s t
  have h₉ := h.caps.heavy_nine h.formula.cycle h.count he (Set.Subset.refl _)
    (fun _ _ h0 => (h.min.any_five h.formula.cycle h0).1)
  have := Set.ncard_union_le sᶜ t;have := h.inside;have := Set.ncard_mono hp
  have hv : (active b V).ncard = 9 := by unfold V;omega
  obtain ⟨Y,hy,Z,hz,hr,hr',ha⟩ := FyAny.split h.caps h.formula.cycle h.min h.count he hv
  have ha' := (High.split_ranks (h.caps.no_pure h.formula.cycle he hv.le ha hy hz)
    hy hz he ha hr hr').1
  have hh : rectangle P (rightDirs V) ≤ hull c t := by
    refine rect_le h.plane fun p hp q hq => ?_
    have hl : V ≤ byRows ((hull c t).comap (fan p)) := by
      unfold V;rw [← ha.basis he hy hz]
      refine sup_le ((span_singleton_le_iff_mem _ _).mpr ?_) ((span_singleton_le_iff_mem _ _).mpr ?_)
      · refine mem_rows.mpr fun i => ?_
        have hu := h.shape_hit h.shape ((cPart_dim _).trans hr) (columns Y) hy
          (dy_cols hp (Pi.single i (1 : F₃)))
        simpa [dy,vecMulVec_mul,Matrix.row,fan_apply,Submodule.mem_comap] using hu
      refine mem_rows.mpr fun i => ?_
      have hu := h.shape_hit h.shape ((cPart_dim _).trans hr') (columns Z) hz
        (dy_cols hp (Pi.single i (1 : F₃)))
      simpa [dy,vecMulVec_mul,Matrix.row,fan_apply,Submodule.mem_comap] using hu
    exact right_min.mpr hl hq
  have hm := ha'.ge.trans (rank_le_rows ((right_min.mp (le_refl (rightDirs V))) (add_mem hy hz)))
  have he' := Submodule.eq_of_le_of_finrank_le hh
    (by rw [rect_dim h.plane];exact (width_le c t).trans (h₄.trans (Nat.mul_le_mul_left 2 hm)))
  exact fun _ hi => ⟨ht hi,fun hu => h.exterior hu (he'.ge (mem_hull c hi)).1⟩

theorem at_two (ht : t ⊆ s) (h₂ : t.ncard = 2) (hd : 1 ≤ finrank F₃ (focus b s t)) :
    t ⊆ s \ u := by
  obtain ⟨Q,hq,hl,he⟩ := h.shape_hiding h.shape ht h₂ hd
  exact fun _ hi => ⟨ht hi,fun hu => h.exterior hu (he.le (mem_hull c hi)).1⟩

end FyZone

abbrev fyPay (b : I → M F₃) (s t : Set I) := finrank F₃ (focus b s t)

/-- The top set and the remaining nonempty contributions after splitting. -/
structure FyTiles (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (L : Lines F₃) (d : Set I) (C : Finset (Set I)) : Prop
    extends FyWide a b c s P S T u g w where
  line : finrank F₃ L = 1
  bottom : rectangle P L ≤ S
  top : d = w \ active a (rectangle P L)
  tiles : ∀ t ∈ C, t ⊆ w ∩ active a (rectangle P L) ∧ readWidth a S t ≤ 2 ∧ 1 ≤ fyPay b s t
  disjoint : ∀ t ∈ C, ∀ v ∈ C, t ≠ v → Disjoint t v
  budget : w.ncard ≤ fyPay b s d + (∑ t ∈ C, fyPay b s t) + 6

theorem FyWide.tiles (h : FyWide a b c s P S T u g w) :
    ∃ L d C, FyTiles a b c s P S T u g w L d C := by
  obtain ⟨z,hz,hz'⟩ := h.shape.axis
  have ha : rectangle P (F₃ ∙ z) ≤ S := rect_le h.plane fun v hv u hu =>
    (show u ∈ fiber S v from (span_singleton_le_iff_mem _ _).mpr (hz' v hv) hu)
  obtain ⟨C,hC,hd,h₀⟩ := h.tiled hz ha
  refine ⟨_,_,C.filter (fun t => 1 ≤ fyPay b s t),h,finrank_span_singleton hz,ha,rfl,?_,?_,?_⟩
  · intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    exact ⟨(hC t ht).1,(hC t ht).2,hp⟩
  · exact fun _ ht _ hv => hd _ (mem_filter.mp ht).1 _ (mem_filter.mp hv).1
  rwa [Finset.sum_subset (Finset.filter_subset _ _)
    (fun t ht hn => by have : ¬ 1 ≤ fyPay b s t := fun he => hn (mem_filter.mpr ⟨ht,he⟩);omega)]

variable {C : Finset (Set I)}

namespace FyTiles

variable (h : FyTiles a b c s P S T u g w L d C)
include h

theorem top_sub : d ⊆ w := h.top.le.trans Set.sdiff_subset

theorem top_read : readWidth a S d ≤ 3 := by
  have hh : rectangle P L ≤ omitOn a S d := by
    refine le_inf h.bottom fun X hx => mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_
    exact (h.top.le hi).2 ⟨_,hx,hn⟩
  have := finrank_mono hh;rw [rect_dim h.plane,h.line] at this
  have := read_sum a S d;have := h.dim
  unfold omitOn at *;omega

theorem top_size : d.ncard ≤ 7 := by
  have hh := h.caps.pencil' h.formula h.line
    (show rectangle P L ≤ byRows L from inf_le_right) (by rw [rect_dim h.plane,h.line]) (.refl _)
  have he : active a (rectangle P L) ⊆ s := (active_mono a h.bottom).trans h.scope
  have := Set.ncard_sdiff_add_ncard_of_subset he;have := h.size
  have := Set.ncard_mono (h.top.le.trans (Set.sdiff_subset_sdiff_left h.sub_w))
  omega

theorem tile_sub (ht : t ∈ C) : t ⊆ w := (h.tiles t ht).1.trans Set.inter_subset_left

theorem apart (ht : t ∈ C) : Disjoint t d :=
  Set.disjoint_left.mpr fun _ hi hj => (h.top.le hj).2 ((h.tiles t ht).1 hi).2

theorem tile_rank (ht : t ∈ C) : readWidth a S t ≤ 2 := (h.tiles t ht).2.1

theorem tile_size (ht : t ∈ C) : t.ncard ≤ 5 := by
  have := h.zone.limits ((h.tile_sub ht).trans h.sub_w);have := h.tile_rank ht;omega

theorem top_cost :
    fyPay b s d ≤ 3 ∧ (1 ≤ fyPay b s d → 2 ≤ d.ncard) ∧
    (2 ≤ fyPay b s d → 4 ≤ d.ncard ∧ (d.ncard = 4 → d ⊆ s \ u)) ∧
    (3 ≤ fyPay b s d → d.ncard = 7) := by
  have ht := h.top_sub.trans h.sub_w
  have := h.top_size
  unfold fyPay
  refine ⟨(h.zone.confined (by omega) (h.top_read.trans (by decide))).1 (by omega),?_,?_,?_⟩
  · intro hn
    by_contra! hsmall
    have := h.single_drop h.shape ht (by omega);omega
  · intro hn
    refine ⟨?_,fun he => h.zone.top_four ht he.le hn⟩
    by_contra! hsmall
    have := h.three_drop h.shape ht (by omega);omega
  intro hn
  have := h.caps.any_twelve h.formula.cycle h.min h.count hn (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ d;have := h.inside;omega

theorem cost (ht : t ∈ C) :
    1 ≤ fyPay b s t ∧ fyPay b s t ≤ 2 ∧ 2 ≤ t.ncard ∧
    (t.ncard = 2 → t ⊆ s \ u) ∧ (2 ≤ fyPay b s t → t.ncard = 5) := by
  have hp := (h.tile_sub ht).trans h.sub_w
  have hn : 1 ≤ finrank F₃ (focus b s t) := (h.tiles _ ht).2.2
  have := h.tile_size ht
  unfold fyPay
  refine ⟨hn,?_,?_,fun he => h.zone.at_two hp he hn,?_⟩
  · by_contra! hd
    have := h.caps.any_twelve h.formula.cycle h.min h.count hd (focus_scope _ _ _)
    have := Set.ncard_union_le sᶜ t;have := h.inside;omega
  · by_contra! he
    have := h.single_drop h.shape hp (by omega);omega
  intro hd
  by_contra he
  have hr := h.tile_rank ht
  have hn := (h.zone.split_four hp (by omega) hd).1
  have := (h.zone.low_space hn hp hd).1
  have := read_sum a S t;have := h.dim
  unfold omitOn at *;omega

theorem cover : d.ncard + (∑ t ∈ C, t.ncard) ≤ w.ncard := by
  suffices hk : ∀ (A : Finset (Set I)) (F : Set I), A ⊆ C →
      d ⊆ F → (∀ t ∈ A, t ⊆ F) → d.ncard + (∑ t ∈ A, t.ncard) ≤ F.ncard from
    hk C w (Finset.Subset.refl _) h.top_sub (fun _ => h.tile_sub)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ _ hd _ => by simpa using Set.ncard_mono hd
  | @insert t A ht ih =>
    intro F hs hd hf
    rw [Finset.sum_insert ht]
    have hm := Finset.insert_subset_iff.mp hs
    have hh := hf t (mem_insert_self _ _)
    have := ih (F \ t) hm.2 (Set.subset_sdiff.mpr ⟨hd,(h.apart hm.1).symm⟩)
      (fun v hv => Set.subset_sdiff.mpr ⟨hf v (mem_insert_of_mem hv),
        h.disjoint v (hm.2 hv) t hm.1 (ne_of_mem_of_not_mem hv ht)⟩)
    have := Set.ncard_sdiff_add_ncard_of_subset hh;omega

theorem count_tiles {B : Finset (Set I)} (hb : B ⊆ C) (hpair : ∀ t ∈ B, t.ncard ≠ 2) :
    5 * (∑ t ∈ B, fyPay b s t) ≤ 2 * (∑ t ∈ B, t.ncard) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun t ht => by have := hpair t ht;have := h.cost (hb ht);omega

theorem count_all :
    5 * (∑ t ∈ C, fyPay b s t) ≤ 2 * (∑ t ∈ C, t.ncard) + 1 := by
  by_cases hn : ∀ t ∈ C, t.ncard ≠ 2
  · have := h.count_tiles (Finset.Subset.refl _) hn;omega
  push Not at hn
  obtain ⟨t,ht,he⟩ := hn
  have hm := h.count_tiles (erase_subset t C) (by
    intro v hv hev
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    exact h.no_disjoint_pairs h.shape ((h.tile_sub hv).trans h.sub_w) hev (h.cost hv).1
      ((h.tile_sub ht).trans h.sub_w) he (h.cost ht).1 (h.disjoint _ hv _ ht hn))
  rw [← Finset.add_sum_erase _ (fun t => fyPay b s t) ht,
    ← Finset.add_sum_erase _ (fun t => t.ncard) ht]
  have := h.cost ht;omega

theorem is_ten : w.ncard = 10 := by
  have := h.numbers
  have := h.cover;have := h.budget;have := h.top_cost;have := h.count_all
  by_contra hn
  have hd : d.ncard = 4 := by omega
  have hp := h.top_cost.2.2.1 (by omega) |>.2 hd
  have hm := h.count_tiles (Finset.Subset.refl _) (by
    intro t ht he
    have hh := Set.union_subset ((h.cost ht).2.2.2.1 he) hp
    have := Set.ncard_mono hh;have := Set.ncard_union_eq (h.apart ht);omega)
  omega

theorem top_ne_pair (ht : d ⊆ g) (hd : 1 ≤ fyPay b s d) : 3 ≤ d.ncard := by
  by_contra! hn
  have hh := h.zone.at_two (h.top_sub.trans h.sub_w)
    (by have := h.top_cost;omega) hd
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := d)).mp (by have := h.top_cost;omega)
  exact (hh hi).2 (h.sub_g (ht hi))

theorem top_ne_four (ht : d ⊆ g) (hd : 2 ≤ fyPay b s d) : 5 ≤ d.ncard := by
  by_contra! hn
  have hh := h.zone.top_four (h.top_sub.trans h.sub_w) (by omega) hd
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := d)).mp (by have := h.top_cost;omega)
  exact (hh hi).2 (h.sub_g (ht hi))

theorem ne_pair (ht : t ∈ C) (hg : t ⊆ g) : 3 ≤ t.ncard := by
  by_contra! hn
  have := h.cost ht
  have hh := this.2.2.2.1 (by omega)
  obtain ⟨i,hi⟩ := (Set.ncard_pos (s := t)).mp (by omega)
  exact (hh hi).2 (h.sub_g (hg hi))

theorem low_one (ht : t ∈ C) (hg : t ⊆ g)
    (hl : t.ncard ≤ fyPay b s t + readWidth a S t) :
    fyPay b s t = 1 ∧ t.ncard = 3 := by
  have := h.cost ht;have := h.tile_rank ht;have := h.ne_pair ht hg;omega

theorem top_three (ht : ∀ t ∈ C, t ⊆ g → fyPay b s t = 1)
    (hg : ∀ t ∈ C, t ⊆ g) (hd : d.ncard = 4 → fyPay b s d ≤ 1) : fyPay b s d = 3 := by
  have hsum : 3 * (∑ t ∈ C, fyPay b s t) ≤ ∑ t ∈ C, t.ncard := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun t hv => by rw [ht t hv (hg t hv),Nat.mul_one];exact h.ne_pair hv (hg t hv)
  have := h.budget;have := h.cover;have := h.top_cost;have := h.is_ten;omega

theorem no_eight (hk : finrank F₃ (relations a c S T s) = 8) : False := by
  have hg := (h.at_eight hk).1.ge
  have hl (t) (ht : t ⊆ g) : t.ncard ≤ fyPay b s t + readWidth a S t := by
    have := h.lift ht;unfold fyPay;omega
  have hd := h.top_sub.trans hg
  have he := h.top_three (fun t ht hh => (h.low_one ht hh (hl t hh)).1)
    (fun t ht => (h.tile_sub ht).trans hg) (by have := h.top_ne_four hd;omega)
  have := hl d hd;have := h.top_read;have := h.top_cost;omega

end FyTiles

end

omit [Fintype I] in
theorem fy_omit_union (a : I → M F₃) (S : Family F₃) (s t : Set I) :
    omitOn a S (s ∪ t) = omitOn a S s ⊓ omitOn a S t := by
  ext X
  simp only [omitOn,Submodule.mem_inf,mem_perp_hull,Set.mem_union]
  grind

theorem fy_dirs_line (hq : finrank F₃ Q = 1) (ht : H ≤ byCols Q) (hd : 1 ≤ finrank F₃ H) :
    leftDirs H = Q := by
  refine Submodule.eq_of_le_of_finrank_le (left_min.mpr ht) ?_
  have hm := finrank_mono (left_min.mp (le_refl (leftDirs H)))
  rw [cols_dim] at hm
  change finrank F₃ H ≤ 3 * finrank F₃ (leftDirs H : Lines F₃) at hm
  rw [hq];omega

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}

namespace FyZone

variable (h : FyZone a b c s P S T u)
include h

theorem shadow_dim (hq : finrank F₃ Q = 1) :
    finrank F₃ (S ⊓ rectangle P (normal Q) : Family F₃) = 3 := by
  have hj := finrank_sup_add_finrank_inf_eq S (rectangle P (normal Q))
  rw [shape_span h.shape hq,cols_dim,h.plane,rect_dim h.plane,plane_normal hq,h.dim] at hj
  omega

theorem shadow (hq : finrank F₃ Q = 1) (ht : focus b s t ≤ byCols Q)
    (hd : 1 ≤ fyPay b s t) : omitOn a S t ≤ S ⊓ rectangle P (normal Q) := by
  have hm := left_min.mpr (h.focus_cols t)
  rw [fy_dirs_line hq ht hd] at hm
  have hl := FyArray.reverse hm
  rw [normal_normal] at hl
  exact le_inf inf_le_left (le_inf (inf_le_left.trans h.block) (right_min.mp hl))

theorem shadow_eq (hq : finrank F₃ Q = 1) (ht : focus b s t ≤ byCols Q)
    (hd : 1 ≤ fyPay b s t) (hr : readWidth a S t ≤ 2) :
    omitOn a S t = S ⊓ rectangle P (normal Q) := by
  refine Submodule.eq_of_le_of_finrank_le (h.shadow hq ht hd) ?_
  rw [h.shadow_dim hq]
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 := (read_sum a S t).trans h.dim
  omega

theorem shadow_size (ht : t ⊆ s) (hv : v ⊆ s)
    (he : omitOn a S t = omitOn a S v) (hr : readWidth a S t ≤ 2) :
    (t ∪ v).ncard ≤ 5 := by
  have hs : readWidth a S (t ∪ v) + finrank F₃ (omitOn a S (t ∪ v)) = 5 :=
    (read_sum a S (t ∪ v)).trans h.dim
  rw [fy_omit_union,← he,inf_idem] at hs
  have he : readWidth a S t + finrank F₃ (omitOn a S t) = 5 := (read_sum a S t).trans h.dim
  have := h.limits (Set.union_subset ht hv);omega

end FyZone

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}
variable {C : Finset (Set I)}

namespace FyTiles

variable (h : FyTiles a b c s P S T u g w L d C)
include h

theorem one_low (hk : finrank F₃ (relations a c S T s) = 6)
    (ht : t ∈ C) (htg : t ⊆ g) (hv : v ∈ C) (hvg : v ⊆ g) : t = v := by
  obtain ⟨_,_,_,_,hl,hc,_⟩ := h.at_six_case hk
  have he := (h.zone.shadow_eq (normal_line hl) ((fy_focus_mono htg).trans hc)
    (h.cost ht).1 (h.tile_rank ht)).trans
    (h.zone.shadow_eq (normal_line hl) ((fy_focus_mono hvg).trans hc)
      (h.cost hv).1 (h.tile_rank hv)).symm
  have := h.zone.shadow_size ((h.tile_sub ht).trans h.sub_w) ((h.tile_sub hv).trans h.sub_w)
    he (h.tile_rank ht)
  by_contra hn
  have := Set.ncard_union_eq (h.disjoint _ ht _ hv hn)
  have := h.ne_pair ht htg;have := h.ne_pair hv hvg;omega

theorem bottom_dim : finrank F₃ (rectangle P L) = 2 := by rw [rect_dim h.plane,h.line]

theorem no_four (hk : finrank F₃ (relations a c S T s) = 6) (hz : 4 ≤ (s \ u).ncard) :
    False := by
  obtain ⟨R,hr⟩ := h.zone.at_four hk.ge hz
  obtain rfl := h.zone.one_ruling h.bottom hr.small h.bottom_dim hr.planeJ h.line hr.line
    inf_le_right hr.ruling
  have he := h.zone.ruling_eq hr.small hr.planeJ hr.line hr.ruling
  have ha := hr.visible;have hn := hr.eleven (by omega)
  rw [he] at ha hn
  have hh (t) (ht : t ∈ C) : t ⊆ g := fun i hi =>
    (h.decompose.le (h.tile_sub ht hi)).resolve_right fun hu => hu.2 (ha ((h.tiles _ ht).1 hi).2)
  have hsum : (∑ t ∈ C, fyPay b s t) ≤ 1 := by
    rcases C.eq_empty_or_nonempty with h0 | ⟨t,ht⟩
    · simp [h0]
    rw [Finset.sum_eq_single_of_mem t ht (fun v hv hn => False.elim
      (hn (h.one_low hk hv (hh v hv) ht (hh t ht))))]
    exact h.three_drop h.shape ((h.tile_sub ht).trans h.sub_w)
      (hr.three h.toFiveSlice (hh t ht) (h.tile_rank ht) (by rw [he];exact (h.tiles _ ht).1.trans Set.inter_subset_right))
  have := Set.ncard_sdiff_add_ncard_of_subset (ha.trans h.sub);have := h.size
  have := Set.ncard_mono (h.top.le.trans (Set.sdiff_subset_sdiff_left h.sub_w))
  have := h.top_cost;have := h.budget;have := h.is_ten;omega

theorem black : Disjoint g (s \ u) := Set.disjoint_left.mpr fun _ hg hi => hi.2 (h.sub_g hg)

theorem tail_sub (ht : t ⊆ g) : t ∪ s \ u ⊆ w :=
  (Set.union_subset_union_left _ ht).trans h.decompose.ge

theorem enlarge (ht : t ⊆ g) :
    t.ncard + (s \ u).ncard + finrank F₃ (relations a c S T s) ≤
      fyPay b s (t ∪ s \ u) + readWidth a S t + 8 := by
  obtain ⟨Z,hz,hz0,he,_⟩ := h.witness
  have hh := h.toFiveOuter.lower h.pencil ((h.tail_sub ht).trans h.sub_w)
  rwa [Set.ncard_union_eq (h.black.mono_left ht),h.zone.product_drop,
    (h.word_rank hz hz0 (ht.trans he.le)).1] at hh

theorem seven_small (hk : finrank F₃ (relations a c S T s) = 7)
    (ht : t ⊆ g) (hr : readWidth a S t ≤ 2) : t.ncard ≤ 4 := by
  have he := h.enlarge ht
  have hh := (h.at_seven hk).2.1
  have := h.zone.limits (ht.trans (h.sub_g.trans h.sub))
  have hm := read_union a S t (s \ u)
  have := read_le a S (s \ u);have := Set.ncard_union_le t (s \ u)
  have := (h.zone.confined (t := t ∪ s \ u) (by omega) (by omega)).1 (by omega)
  unfold fyPay at *;omega

theorem seven_gain (hk : finrank F₃ (relations a c S T s) = 7)
    (ht : t ⊆ w) (hg : ¬ t ⊆ g) :
    readWidth a S (t ∩ g) + 1 ≤ readWidth a S t := by
  have he := h.at_seven hk
  have hh := Set.union_subset ht (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge)
  have hh' : g < t ∪ g := lt_of_le_not_ge Set.subset_union_right fun hn =>
    hg (Set.subset_union_left.trans hn)
  have := Set.ncard_lt_ncard hh'
  have := h.projection hh (by omega);have := read_submod a S t g;omega

theorem seven_one (hk : finrank F₃ (relations a c S T s) = 7)
    (ht : t ∈ C) : fyPay b s t = 1 := by
  have := h.cost ht;have := h.tile_rank ht
  by_cases hg : t ⊆ g
  · have := h.seven_small hk hg (h.tile_rank ht);omega
  have := h.seven_gain hk (h.tile_sub ht) hg
  have := h.zone.limits (Set.inter_subset_right.trans (h.sub_g.trans h.sub) : t ∩ g ⊆ s)
  have := Set.ncard_union_add_ncard_inter t g
  have := Set.ncard_mono (Set.union_subset (h.tile_sub ht)
    (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge))
  have := h.at_seven hk;omega

theorem top_bottom : rectangle P L ≤ omitOn a S d :=
  le_inf h.bottom fun _ hx => mem_perp_hull.mpr fun _ hi => by_contra fun hn =>
    (h.top.le hi).2 ⟨_,hx,hn⟩

theorem top_eq (hr : 3 ≤ readWidth a S d) : omitOn a S d = rectangle P L := by
  refine (Submodule.eq_of_le_of_finrank_le h.top_bottom ?_).symm
  have he : readWidth a S d + finrank F₃ (omitOn a S d) = 5 := (read_sum a S d).trans h.dim
  rw [h.bottom_dim];omega

theorem off (ht : t ⊆ w) (hd : ¬ t ⊆ d) (hp : 1 ≤ fyPay b s t)
    (hr : readWidth a S t ≤ 2) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S t ≤ perp (byCols Q) ∧
      normal L ⊔ Q = ⊤ ∧ (rectangle P L ⊓ omitOn a S t : Family F₃) = ⊥ ∧
      S ≤ rectangle P L ⊔ omitOn a S t := by
  obtain ⟨Q,hq,hl,hc⟩ := h.axis hr hp
  have he := h.zone.shadow_eq hq hc hp hr
  have hn : ¬ L ≤ normal Q := by
    intro hn
    have hh : rectangle P L ≤ omitOn a S t := he.ge.trans' (le_inf h.bottom
      (le_inf inf_le_left (fun X hx => mem_rows.mpr fun i => hn (mem_rows.mp hx.2 i))))
    refine hd fun i hi => h.top.ge ⟨ht hi,?_⟩
    rintro ⟨X,hx,hX⟩;exact hX (mem_perp_hull.mp (hh hx).2 i hi)
  have he' : normal L ⊔ Q = ⊤ := by
    have hv : normal L < normal L ⊔ Q := lt_of_le_not_ge le_sup_left (fun h => hn (by
      have := FyArray.reverse (le_sup_right.trans h)
      rwa [normal_normal] at this))
    have hh := finrank_lt_finrank_of_lt hv;rw [plane_normal h.line] at hh
    exact Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le (normal L ⊔ Q)
                                             rw [dimV] at *;omega)
  have hdis : Disjoint L (normal Q) := by
    refine Submodule.disjoint_def.mpr fun x hx hx' => by_contra fun hx0 => ?_
    have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
      ((finrank_span_singleton hx0).trans h.line.symm)
    exact hn (he.ge.trans ((span_singleton_le_iff_mem _ _).mpr hx'))
  have hb : (rectangle P L ⊓ omitOn a S t : Family F₃) = ⊥ := by
    apply Disjoint.eq_bot
    refine Submodule.disjoint_def.mpr fun X hx hx' => ?_
    ext i j
    exact congrFun (Submodule.disjoint_def.mp hdis _ (mem_rows.mp hx.2 i)
      (mem_rows.mp (he.le hx').2.2 i)) j
  refine ⟨Q,hq,hl,he',hb,?_⟩
  have hj := finrank_sup_add_finrank_inf_eq (rectangle P L) (omitOn a S t)
  rw [hb,finrank_bot,h.bottom_dim] at hj
  have hm : finrank F₃ (omitOn a S t) = 3 := he ▸ h.zone.shadow_dim hq
  exact (Submodule.eq_of_le_of_finrank_le (sup_le h.bottom inf_le_left)
    (show finrank F₃ S ≤ finrank F₃ (rectangle P L ⊔ omitOn a S t : Family F₃) by rw [h.dim];omega)).ge

theorem top_split (ht : t ⊆ w) (hd : ¬ t ⊆ d) (hp : 1 ≤ fyPay b s t)
    (hr : readWidth a S t ≤ 2) (hrd : 3 ≤ readWidth a S d) :
    readWidth a S (d ∪ t) = 5 ∧ fyPay b s (d ∪ t) ≤ fyPay b s d + fyPay b s t := by
  obtain ⟨Q,hq,hl,he,hb,hs⟩ := h.off ht hd hp hr
  have hh := h.top_eq hrd
  constructor
  · have hm : readWidth a S (d ∪ t) + finrank F₃ (omitOn a S (d ∪ t)) = 5 :=
      (read_sum a S _).trans h.dim
    rwa [fy_omit_union,hh,hb,finrank_bot,Nat.add_zero] at hm
  have hj : omitOn a S d ≤ perp (byCols (normal L)) := by
    rw [hh,perp_cols,normal_normal];exact inf_le_right
  have hw := finrank_mono (h.shape_divide h.shape (by rwa [hh]) hj hl
    (by rw [he];exact left_min.mp le_top))
  have := finrank_sup_add_finrank_inf_eq (focus b s d) (focus b s t)
  unfold fyPay;omega

theorem seven_heavy (hk : finrank F₃ (relations a c S T s) = 7)
    (hn : 7 ≤ d.ncard ∨ (5 ≤ d.ncard ∧ ¬ s \ u ⊆ d)) : d ⊆ g ∧ 3 ≤ readWidth a S d := by
  have hr : d ⊆ g → 3 ≤ readWidth a S d := fun hg => by
    by_contra! he;have := h.seven_small hk hg (by omega);omega
  by_cases hg : d ⊆ g
  · exact ⟨hg,hr hg⟩
  have := h.seven_gain hk h.top_sub hg
  have := h.top_read
  have := h.seven_small hk (Set.inter_subset_right : d ∩ g ⊆ g) (by omega)
  have := h.at_seven hk;have := Set.ncard_union_add_ncard_inter d g
  have := Set.ncard_mono (Set.union_subset h.top_sub
    (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge))
  by_cases hh : 7 ≤ d.ncard
  · omega
  have hp := h.zone.silent_cost
  have hl := h.off (Set.subset_union_right.trans h.decompose.ge)
  have hd := (hn.resolve_left hh).2
  obtain ⟨_,_,_,_,_,hs⟩ := hl hd (by unfold fyPay;omega) ((read_le _ _ _).trans (by omega))
  exfalso;apply hg;intro i hi
  refine (h.decompose.le (h.top_sub hi)).resolve_right fun hu => ?_
  obtain ⟨X,hx,hX⟩ := (h.shape_full h.shape).ge (h.sub_w (h.top_sub hi))
  obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp (hs hx)
  exact hX (by rw [Matrix.mul_add,trace_add,mem_perp_hull.mp (h.top_bottom hA).2 i hi,
    mem_perp_hull.mp hB.2 i hu,add_zero])

theorem seven_top (hk : finrank F₃ (relations a c S T s) = 7) :
    fyPay b s d ≤ 2 ∧ (2 ≤ fyPay b s d → 5 ≤ d.ncard) := by
  have := h.at_seven hk;have := h.top_cost
  constructor
  · by_contra! hh
    obtain ⟨hg,hr⟩ := h.seven_heavy hk (.inl (by omega))
    have hd : ¬ s \ u ⊆ d := by
      intro hd
      obtain ⟨i,hi⟩ := (Set.ncard_pos (s := s \ u)).mp (by omega)
      exact hi.2 (h.sub_g (hg (hd hi)))
    have := h.zone.silent_cost
    have := (h.top_split (Set.subset_union_right.trans h.decompose.ge) hd (by unfold fyPay;omega)
      ((read_le _ _ _).trans (by omega)) hr).2
    have hm : fyPay b s (s \ u) ≤ 1 := h.focus_one (by omega)
    have := h.enlarge hg;have := h.top_read;omega
  intro hd
  by_contra! he
  have := Set.ncard_mono ((h.top_cost.2.2.1 hd).2 (by omega));omega

theorem seven_pair (hk : finrank F₃ (relations a c S T s) = 7) : s \ u ∈ C := by
  have := h.seven_top hk
  by_contra hn
  have hsum : 3 * (∑ t ∈ C, fyPay b s t) ≤ ∑ t ∈ C, t.ncard := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [h.seven_one hk ht,Nat.mul_one]
    by_contra! hs
    have := h.cost ht;have := h.at_seven hk
    exact hn ((Set.eq_of_subset_of_ncard_le ((h.cost ht).2.2.2.1 (by omega))
      (by omega)) ▸ ht)
  have := h.top_cost;have := h.is_ten;have := h.cover;have := h.budget;omega

theorem no_seven (hk : finrank F₃ (relations a c S T s) = 7) : False := by
  have hh := h.seven_pair hk
  let B := C.erase (s \ u)
  have hv (t) (ht : t ∈ B) : t ⊆ g := by
    obtain ⟨hn,ht⟩ := mem_erase.mp ht
    exact fun _ hi => (h.decompose.le (h.tile_sub ht hi)).resolve_right
      (Set.disjoint_left.mp (h.disjoint _ ht _ hh hn) hi)
  have hs : 3 * (∑ t ∈ B, fyPay b s t) ≤ ∑ t ∈ B, t.ncard := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun t ht => by
      rw [h.seven_one hk (mem_of_mem_erase ht),Nat.mul_one]
      exact h.ne_pair (mem_of_mem_erase ht) (hv t ht)
  have hm := Finset.add_sum_erase C (fun t => fyPay b s t) hh
  have hl := Finset.add_sum_erase C (fun t => t.ncard) hh
  have := h.seven_one hk hh;have := h.at_seven hk
  have := h.seven_top hk;have := h.top_cost;have := h.cover;have := h.budget
  unfold B at hs
  obtain ⟨t,ht⟩ : B.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    unfold B at he;rw [he,sum_empty] at hm;omega
  have hn : ¬ s \ u ⊆ d := by
    intro hn
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := s \ u)).mp (by omega)
    exact Set.disjoint_left.mp (h.apart hh) hi (hn hi)
  have := h.top_ne_pair (show d ⊆ g from fun _ hi => (h.decompose.le (h.top_sub hi)).resolve_right
    (Set.disjoint_left.mp (h.apart hh).symm hi))
  obtain ⟨hg,hr⟩ := h.seven_heavy hk (.inr ⟨by omega,hn⟩)
  have ht' := mem_of_mem_erase ht
  have htd : ¬ t ⊆ d := by
    intro htd
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := t)).mp (by have := h.cost ht';omega)
    exact Set.disjoint_left.mp (h.apart ht') hi (htd hi)
  have := (h.top_split (h.tile_sub ht') htd (h.cost ht').1 (h.tile_rank ht') hr).1
  have := read_mono a S (Set.union_subset hg (hv t ht));omega

theorem last (hk : finrank F₃ (relations a c S T s) = 6) :
    (s \ u).ncard = 3 ∧ g.ncard = 7 ∧ readWidth a S g = 3 := by
  have := h.at_six_case hk;have hh : ¬ 4 ≤ (s \ u).ncard := h.no_four hk;have := h.is_ten;omega

theorem six_gain (hk : finrank F₃ (relations a c S T s) = 6)
    (ht : t ⊆ w) (hg : ¬ t ⊆ g) :
    readWidth a S (t ∩ g) + 1 ≤ readWidth a S t := by
  have := h.last hk
  have hh := Set.union_subset ht (show g ⊆ w from Set.subset_union_left.trans h.decompose.ge)
  have hh' : g < t ∪ g := lt_of_le_not_ge Set.subset_union_right fun hn =>
    hg (Set.subset_union_left.trans hn)
  have := Set.ncard_lt_ncard hh'
  have := read_submod a S t g
  by_cases hn : 9 ≤ (t ∪ g).ncard
  · have := h.projection hh hn;omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (w \ (t ∪ g)).ncard ≠ 0 by
      have := Set.ncard_sdiff_add_ncard_of_subset hh;have := h.is_ten;omega)
  have hm := Set.ncard_union_eq (show Disjoint (t ∪ g) {i} from
    Set.disjoint_left.mpr fun _ hj he => hi.2 (he ▸ hj))
  rw [Set.ncard_singleton] at hm
  have := h.projection (Set.union_subset hh (Set.singleton_subset_iff.mpr hi.1)) (by omega)
  have := read_union a S (t ∪ g) {i};have he := read_le a S {i};rw [Set.ncard_singleton] at he
  omega

theorem six_low (hk : finrank F₃ (relations a c S T s) = 6)
    (ht : t ∈ C) (hn : 3 ≤ (t ∩ g).ncard) : t ⊆ g := by
  by_contra hg
  have := h.six_gain hk (h.tile_sub ht) hg
  have := (h.zone.limits (Set.inter_subset_right.trans (h.sub_g.trans h.sub))).2.1 hn
  have := h.tile_rank ht;omega

theorem six_upper (hk : finrank F₃ (relations a c S T s) = 6) :
    readWidth a S (d ∩ g) ≤ 2 := by
  obtain ⟨_,_,_,hd,hr,_⟩ := h.at_six_case hk
  by_contra! hh
  have he : rectangle P L ≤ omitOn a S (d ∩ g) :=
    h.top_bottom.trans (inf_le_inf_left _ (perp_anti (hull_mono _ Set.inter_subset_left)))
  have hj : omitOn a S g ≤ omitOn a S (d ∩ g) :=
    inf_le_inf_left _ (perp_anti (hull_mono _ Set.inter_subset_right))
  have hm : finrank F₃ (omitOn a S (d ∩ g)) ≤ 2 := by
    have := read_sum a S (d ∩ g);have := h.dim;unfold omitOn;omega
  have hv := (Submodule.eq_of_le_of_finrank_le hj (hm.trans hd.ge)).trans
    (Submodule.eq_of_le_of_finrank_le he (hm.trans h.bottom_dim.ge)).symm
  have hb := finrank_mono (right_min.mpr (show omitOn a S g ≤ byRows L from
    hv.le.trans inf_le_right))
  exact absurd (hr.ge.trans (hb.trans h.line.le)) (by decide)

theorem top_add (ht : t ∈ C) (hv : v ⊆ d) :
    readWidth a S (v ∪ t) = readWidth a S v + readWidth a S t := by
  have hn : ¬ t ⊆ d := by
    intro hn
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := t)).mp (by have := h.cost ht;omega)
    exact Set.disjoint_left.mp (h.apart ht) hi (hn hi)
  obtain ⟨_,_,_,_,_,hs⟩ := h.off (h.tile_sub ht) hn (h.cost ht).1 (h.tile_rank ht)
  have he : omitOn a S v ⊔ omitOn a S t = S := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) (hs.trans (sup_le_sup ?_ le_rfl))
    exact h.top_bottom.trans (inf_le_inf_left _ (perp_anti (hull_mono _ hv)))
  have hh (t) : readWidth a S t + finrank F₃ (omitOn a S t) = 5 :=
    (read_sum _ _ _).trans h.dim
  have hj := finrank_sup_add_finrank_inf_eq (omitOn a S v) (omitOn a S t)
  rw [← fy_omit_union,he,h.dim] at hj
  have := hh v;have := hh t;have := hh (v ∪ t);omega

theorem top_few (hk : finrank F₃ (relations a c S T s) = 6)
    (ht : t ∈ C) (hn : 3 ≤ (t ∩ g).ncard) : (d ∩ g).ncard ≤ 2 := by
  have hh := h.six_low hk ht hn
  have := h.top_add ht (Set.inter_subset_left : d ∩ g ⊆ d)
  have := h.zone.limits (Set.inter_subset_right.trans (h.sub_g.trans h.sub) : d ∩ g ⊆ s)
  have := h.zone.limits ((h.tile_sub ht).trans h.sub_w)
  have := read_mono a S (Set.union_subset (Set.inter_subset_right : d ∩ g ⊆ g) hh)
  have := Set.ncard_mono (Set.inter_subset_left : t ∩ g ⊆ t)
  have := h.last hk;omega

theorem price_count (ht : t ⊆ w) : (t ∩ g).ncard + (t ∩ (s \ u)).ncard = t.ncard := by
  rw [← Set.ncard_union_eq (h.black.mono Set.inter_subset_right Set.inter_subset_right),
    ← Set.inter_union_distrib_left,← h.decompose,Set.inter_eq_self_of_subset_left ht]

theorem cover_silent : (d ∩ (s \ u)).ncard + (∑ t ∈ C, (t ∩ (s \ u)).ncard) ≤
    (s \ u).ncard := by
  suffices hk : ∀ (A : Finset (Set I)) (F : Set I), A ⊆ C →
      d ∩ (s \ u) ⊆ F → (∀ t ∈ A, t ∩ (s \ u) ⊆ F) →
      (d ∩ (s \ u)).ncard + (∑ t ∈ A, (t ∩ (s \ u)).ncard) ≤ F.ncard from
    hk C _ (Finset.Subset.refl _) Set.inter_subset_right (fun _ _ => Set.inter_subset_right)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ _ hd _ => by simpa using Set.ncard_mono hd
  | @insert t A ht ih =>
    intro F hs hd hf
    rw [Finset.sum_insert ht]
    have hm := Finset.insert_subset_iff.mp hs
    have hh := hf t (mem_insert_self _ _)
    have := ih (F \ (t ∩ (s \ u))) hm.2 (Set.subset_sdiff.mpr ⟨hd,
      (h.apart hm.1).symm.mono Set.inter_subset_left Set.inter_subset_left⟩)
      (fun v hv => Set.subset_sdiff.mpr ⟨hf v (mem_insert_of_mem hv),
        (h.disjoint v (hm.2 hv) t hm.1 (ne_of_mem_of_not_mem hv ht)).mono
          Set.inter_subset_left Set.inter_subset_left⟩)
    have := Set.ncard_sdiff_add_ncard_of_subset hh;omega

theorem top_charge (hn : (d ∩ g).ncard ≤ 4) :
    4 * fyPay b s d ≤ d.ncard + (d ∩ (s \ u)).ncard + 2 ∧
    ((d ∩ g).ncard ≤ 2 → 4 * fyPay b s d ≤ d.ncard + (d ∩ (s \ u)).ncard) := by
  have := h.top_cost;have := h.price_count h.top_sub
  have hp (hd : 1 ≤ fyPay b s d) (he : d.ncard = 2) : (d ∩ (s \ u)).ncard = d.ncard := by
    rw [Set.inter_eq_self_of_subset_left (h.zone.at_two (h.top_sub.trans h.sub_w) he hd)]
  have hh (hd : 2 ≤ fyPay b s d) (he : d.ncard = 4) : (d ∩ (s \ u)).ncard = d.ncard := by
    rw [Set.inter_eq_self_of_subset_left ((h.top_cost.2.2.1 hd).2 he)]
  omega

theorem low_charge (ht : t ∈ C) (hn : (t ∩ g).ncard ≤ 4) :
    4 * fyPay b s t ≤ t.ncard + (t ∩ (s \ u)).ncard + 2 ∧
    ((t ∩ g).ncard ≤ 2 → 4 * fyPay b s t ≤ t.ncard + (t ∩ (s \ u)).ncard) := by
  have := h.cost ht;have := h.price_count (h.tile_sub ht)
  have he (hn : t.ncard = 2) : (t ∩ (s \ u)).ncard = t.ncard := by
    rw [Set.inter_eq_self_of_subset_left ((h.cost ht).2.2.2.1 hn)]
  omega

theorem low_charges {B : Finset (Set I)} (hb : B ⊆ C) (hn : ∀ t ∈ B, (t ∩ g).ncard ≤ 2) :
    4 * (∑ t ∈ B, fyPay b s t) ≤ (∑ t ∈ B, t.ncard) + ∑ t ∈ B, (t ∩ (s \ u)).ncard := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_le_sum fun t ht => (h.low_charge (hb ht) ((hn t ht).trans (by decide))).2 (hn t ht)

theorem demand (hk : finrank F₃ (relations a c S T s) = 6) :
    ∃ t ⊆ g, readWidth a S t ≤ 2 ∧ t.ncard = 5 := by
  by_contra hn
  have hh (t) (ht : t ⊆ g) (hr : readWidth a S t ≤ 2) : t.ncard ≤ 4 := by
    have := h.zone.limits (ht.trans (h.sub_g.trans h.sub))
    have he : t.ncard ≠ 5 := fun he => hn ⟨t,ht,hr,he⟩
    omega
  have ht := h.top_charge (hh _ Set.inter_subset_right (h.six_upper hk))
  have hs := h.cover_silent;have hc := h.cover;have hb := h.budget
  have := h.last hk;have := h.is_ten
  by_cases hsmall : ∀ t ∈ C, (t ∩ g).ncard ≤ 2
  · have := h.low_charges (Finset.Subset.refl _) hsmall;omega
  push Not at hsmall
  obtain ⟨t,ht',he⟩ := hsmall
  have hsum := h.low_charges (erase_subset t C) (by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_erase.mp hv
    by_contra! hlarge
    exact hv (h.one_low hk hv' (h.six_low hk hv' hlarge) ht' (h.six_low hk ht' he)))
  have ht₀ := (h.low_charge ht' (hh _ Set.inter_subset_right
    ((read_mono _ _ Set.inter_subset_left).trans (h.tile_rank ht')))).1
  have := ht.2 (h.top_few hk ht' he)
  rw [← Finset.add_sum_erase _ (fun t => fyPay b s t) ht'] at hb
  rw [← Finset.add_sum_erase _ (fun t => t.ncard) ht'] at hc
  rw [← Finset.add_sum_erase _ (fun t => (t ∩ (s \ u)).ncard) ht'] at hs
  omega

end FyTiles

end

structure FyDemand (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (S T : Family F₃) (u g w : Set I) (L : Lines F₃) (d : Set I) (C : Finset (Set I))
    (t : Set I) : Prop extends FyTiles a b c s P S T u g w L d C where
  product : finrank F₃ (relations a c S T s) = 6
  sub_t : t ⊆ g
  input : readWidth a S t ≤ 2
  five : t.ncard = 5

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}
variable {C : Finset (Set I)}

namespace FyDemand

variable (h : FyDemand a b c s P S T u g w L d C t)
include h

theorem t_scope : t ⊆ s := h.sub_t.trans (h.sub_g.trans h.sub)

theorem f_size : (s \ u).ncard = 3 := (h.last h.product).1

theorem t_read : readWidth a S t = 2 := by
  have := h.zone.limits h.t_scope;have := h.input;have := h.five;omega

theorem eight_t : (t ∪ s \ u).ncard = 8 := by
  rw [Set.ncard_union_eq (h.black.mono_left h.sub_t),h.five,h.f_size]

theorem pay_four : 4 ≤ fyPay b s (t ∪ s \ u) := by
  have := h.enlarge h.sub_t;have := h.f_size;have := h.product;have := h.five;have := h.t_read
  omega

theorem full : readWidth a S (t ∪ s \ u) = 5 := by
  have := h.eight_t;have := h.pay_four
  apply h.zone.full_projection (by omega) _ this
  unfold fyPay at *;omega

theorem f_read : readWidth a S (s \ u) = 3 := by
  have := read_union a S t (s \ u);have := h.t_read;have := h.full;have := h.f_size
  have := read_le a S (s \ u);omega

theorem cut : finrank F₃ (omitOn a S t) = 3 := by
  have := h.t_read;have := read_sum a S t;have := h.dim;unfold omitOn;omega

theorem nothing : (omitOn a S t ⊓ omitOn a S (s \ u) : Family F₃) = ⊥ := by
  rw [← fy_omit_union]
  have := read_sum a S (t ∪ s \ u);have := h.dim;have := h.full
  exact Submodule.finrank_eq_zero.mp (by unfold omitOn;omega)

theorem f_total : (s \ u).ncard ≤ readWidth a (omitOn a S t) (s \ u) := by
  have hh : omitOn a (omitOn a S t) (s \ u) ≤ omitOn a S t ⊓ omitOn a S (s \ u) :=
    le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have he := finrank_mono hh;rw [h.nothing,finrank_bot] at he
  have := h.f_size
  have := read_sum a (omitOn a S t) (s \ u);have := h.cut;unfold omitOn at *;omega

theorem pos : 1 ≤ fyPay b s t := by
  have := h.lift h.sub_t;have := h.product;have := h.five;have := h.t_read
  unfold fyPay;omega

end FyDemand

end

section

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}
variable {C : Finset (Set I)}

namespace FyDemand

variable (h : FyDemand a b c s P S T u g w L d C t)
include h

theorem t_union (hi : i ∈ s \ u) : readWidth a S (t ∪ {i}) = 3 := by
  have hh := read_union a S t {i}
  have hm := read_le a S {i};rw [Set.ncard_singleton] at hm
  obtain ⟨X,hx,hX,_⟩ := fy_pick h.f_total hi
  have hl : omitOn a S (t ∪ {i}) < omitOn a S t := by
    refine lt_of_le_not_ge (inf_le_inf_left _ (perp_anti (hull_mono _ Set.subset_union_left)))
      (fun he => hX (mem_perp_hull.mp (he hx).2 i (Or.inr rfl)))
  have := finrank_lt_finrank_of_lt hl
  have := read_sum a S (t ∪ {i});have := h.cut;have := h.t_read;have := h.dim
  unfold omitOn at *;omega

theorem one_off : ∃ i ∈ s \ u, ¬ rectangle P L ≤ omitOn a S (t ∪ {i}) := by
  by_contra! hh
  have hm : rectangle P L ≤ omitOn a S t ⊓ omitOn a S (s \ u) := by
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := s \ u)).mp (by rw [h.f_size];decide)
    refine le_inf ((hh i hi).trans (inf_le_inf_left _ (perp_anti
      (hull_mono _ Set.subset_union_left)))) (le_inf h.bottom ?_)
    exact fun _ hx => mem_perp_hull.mpr fun j hj =>
      mem_perp_hull.mp ((hh j hj) hx).2 j (Or.inr rfl)
  have he := finrank_mono hm;rw [h.nothing,finrank_bot,h.bottom_dim] at he;omega

theorem one_line (hi : i ∈ s \ u) (hn : ¬ rectangle P L ≤ omitOn a S (t ∪ {i})) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ omitOn a S t ≤ perp (byCols Q) ∧
      focus b s (t ∪ {i}) ≤ byCols Q := by
  let U := omitOn a S (t ∪ {i})
  have hd : finrank F₃ U = 2 := by
    have := read_sum a S (t ∪ {i});have := h.dim;have := h.t_union hi
    unfold U omitOn;omega
  have he : finrank F₃ (rightDirs U : Lines F₃) = 2 := by
    have hc : finrank F₃ U ≤ 2 * finrank F₃ (rightDirs U : Lines F₃) :=
      rect_bound h.plane (inf_le_left.trans h.block)
    have hv := finrank_mono ((fy_focus_mono (Set.subset_union_left : t ⊆ t ∪ {i})).trans
      (h.focus_cols _))
    rw [cols_dim] at hv
    have hp : 1 ≤ finrank F₃ (focus b s t) := h.pos
    change finrank F₃ (focus b s t) ≤ 3 * finrank F₃ (normal (rightDirs U)) at hv
    have hh : finrank F₃ (rightDirs U : Lines F₃) + finrank F₃ (normal (rightDirs U)) = 3 :=
      normal_dim _
    by_contra hn'
    have hm : finrank F₃ (rightDirs U : Lines F₃) = 1 := by omega
    have hl := h.zone.one_ruling h.bottom (show U ≤ S from inf_le_left) h.bottom_dim hd h.line hm
      inf_le_right (right_min.mp le_rfl)
    have hh := h.zone.ruling_eq (show U ≤ S from inf_le_left) hd hm (right_min.mp le_rfl)
    rw [← hl] at hh
    exact hn hh.ge
  have hl := normal_line he
  refine ⟨_,hl,?_,h.focus_cols _⟩
  have hm := h.zone.shadow hl ((fy_focus_mono (Set.subset_union_left : t ⊆ t ∪ {i})).trans
    (h.focus_cols _)) h.pos
  rw [perp_cols];exact hm.trans (inf_le_right.trans inf_le_right)

theorem isolated (hi : i ∈ s \ u) (hy : Y ∈ focus b s (t ∪ {i}))
    (hz : ∀ X ∈ omitOn a S t, X * Y = 0) : Y ∈ focus b s t := by
  obtain ⟨X,hx,hX,_⟩ := fy_pick h.f_total hi
  have hh : seen a X ∩ seen b Y ⊆ {i} := by
    intro j hj
    have hj' : j ∈ t ∪ {i} := by_contra fun hn =>
      hj.2 (mem_perp_hull.mp hy j ⟨h.scope ⟨_,hx.1,hj.1⟩,hn⟩)
    exact hj'.resolve_left fun ht => hj.1 (mem_perp_hull.mp hx.2 _ ht)
  have he := h.formula.single_test hh
  rw [hz X hx,eq_comm] at he
  refine mem_perp_hull.mpr fun j hj => by_contra fun hn => ?_
  have hj' : j ∈ t ∪ {i} := by_contra fun ha => hn (mem_perp_hull.mp hy j ⟨hj.1,ha⟩)
  obtain rfl : j = i := hj'.resolve_left hj.2
  exact smul_ne_zero (mul_ne_zero hX hn) (h.formula.cycle.cycle.live22 h.count j) he

theorem one_omit : ∃ i ∈ s \ u, focus b s (t ∪ {i}) ≤ focus b s t := by
  obtain ⟨i,hi,hn⟩ := h.one_off
  obtain ⟨Q,hq,hl,he⟩ := h.one_line hi hn
  exact ⟨i,hi,fun _ hy => h.isolated hi hy (fun _ hx => perp_cols_mul (hl hx) (he hy))⟩

theorem single_bound (_hi : i ∈ s \ u) : fyPay b s (t ∪ {i}) ≤ 2 := by
  by_contra! hh
  have := h.caps.any_twelve h.formula.cycle h.min h.count hh (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ (t ∪ {i});have := h.inside;have := h.five
  have he := Set.ncard_union_le t {i};rw [Set.ncard_singleton] at he;omega

theorem four_eq : fyPay b s (t ∪ s \ u) = 4 ∧ fyPay b s t = 2 := by
  obtain ⟨i,hi,hh⟩ := h.one_omit
  have hsub := Set.union_subset_union_right t (Set.singleton_subset_iff.mpr hi)
  have he := fy_focus_read (b := b) (s := s) hsub
  have hp := read_le b (focus b s (t ∪ s \ u)) ((t ∪ s \ u) \ (t ∪ {i}))
  have := Set.ncard_sdiff_add_ncard_of_subset hsub
  have ht := Set.ncard_union_eq (show Disjoint t {i} from
    (h.black.mono h.sub_t (Set.singleton_subset_iff.mpr hi)))
  rw [Set.ncard_singleton] at ht
  have := h.eight_t;have := h.five;have := finrank_mono hh;have := h.single_bound hi
  have := finrank_mono (fy_focus_mono (s := s) (b := b) (Set.subset_union_left : t ⊆ t ∪ {i}))
  have := h.pay_four;unfold fyPay at *;omega

theorem only_t (hi : i ∈ s \ u) : focus b s (t ∪ {i}) ≤ focus b s t :=
  (Submodule.eq_of_le_of_finrank_le (fy_focus_mono Set.subset_union_left)
    ((h.single_bound hi).trans h.four_eq.2.ge)).ge

theorem no_bottom : ¬ rectangle P L ≤ omitOn a S (s \ u) := by
  intro hn
  have hd : ¬ t ⊆ d := by
    intro ht
    have hh := finrank_mono (le_inf (h.top_bottom.trans
      (inf_le_inf_left _ (perp_anti (hull_mono _ ht)))) hn :
        rectangle P L ≤ omitOn a S t ⊓ omitOn a S (s \ u))
    rw [h.nothing,h.bottom_dim,finrank_bot] at hh;omega
  have hw : t ⊆ w := Set.subset_union_left.trans (h.tail_sub h.sub_t)
  obtain ⟨Q,hq,hl,he,hb,hs⟩ := h.off hw hd h.pos h.input
  have hv : omitOn a S (s \ u) = rectangle P L := by
    refine (Submodule.eq_of_le_of_finrank_le hn ?_).symm
    rw [h.bottom_dim];have := read_sum a S (s \ u);have := h.dim;have := h.f_read
    unfold omitOn;omega
  have hh : omitOn a S (s \ u) ≤ perp (byCols (normal L)) := by
    rw [hv,perp_cols,normal_normal];exact inf_le_right
  have hu := finrank_mono (h.shape_divide h.shape (by rw [hv,sup_comm];exact hs) hl hh
    (by rw [sup_comm,he];exact left_min.mp le_top))
  have := finrank_sup_add_finrank_inf_eq (focus b s t) (focus b s (s \ u))
  have := h.three_drop h.shape (t := s \ u) Set.sdiff_subset h.f_size.le
  have := h.four_eq;unfold fyPay at *;omega

theorem f_dirs : 2 ≤ finrank F₃ (rightDirs (omitOn a S (s \ u)) : Lines F₃) := by
  let U := omitOn a S (s \ u)
  have hd : finrank F₃ U = 2 := by
    have := read_sum a S (s \ u);have := h.dim;have := h.f_read;unfold U omitOn;omega
  change 2 ≤ finrank F₃ (rightDirs U : Lines F₃)
  by_contra! hsmall
  have hc : finrank F₃ U ≤ 2 * finrank F₃ (rightDirs U : Lines F₃) :=
    rect_bound h.plane (inf_le_left.trans h.block)
  have hr : finrank F₃ (rightDirs U : Lines F₃) = 1 := by omega
  have hl := h.zone.one_ruling h.bottom (show U ≤ S from inf_le_left) h.bottom_dim hd h.line hr
    inf_le_right (right_min.mp le_rfl)
  have hh := h.zone.ruling_eq (show U ≤ S from inf_le_left) hd hr (right_min.mp le_rfl)
  rw [← hl] at hh
  exact h.no_bottom hh.ge

theorem physical_plane :
    ∃ B : Lines F₃, finrank F₃ B = 2 ∧ hull c t ⊓ byCols P ≤ byRows B := by
  obtain ⟨Q,hq,_,hc⟩ := h.axis h.input h.pos
  let B : Lines F₃ := rightDirs (focus b s t)
  have hh : rectangle P B ≤ hull c t ⊓ byCols P := le_inf
    (h.shape_area h.shape hq hc) inf_le_left
  have hm : (hull c t ⊓ byCols P : Family F₃) < hull c t := by
    refine lt_of_le_not_ge inf_le_left fun hn => ?_
    obtain ⟨i,hi⟩ := (Set.ncard_pos (s := t)).mp (by rw [h.five];decide)
    exact h.zone.exterior (h.sub_g (h.sub_t hi)) (hn (mem_hull c hi)).2
  have he := (finrank_lt_finrank_of_lt hm).trans_le (width_le c t)
  have hv := finrank_mono hh;rw [rect_dim h.plane] at hv
  have hc' : 2 ≤ finrank F₃ B := h.four_eq.2.ge.trans (column_ruling_dim hq hc)
  have := h.five
  refine ⟨B,by omega,?_⟩
  exact (Submodule.eq_of_le_of_finrank_le hh
    (by rw [rect_dim h.plane];omega)).ge.trans inf_le_right

end FyDemand

end

theorem fy_on_rows (hv : x ∈ normal Q) (hy : Y ∈ byRows Q) : Y *ᵥ x = 0 := by
  ext i
  exact (dotProduct_comm _ _).trans (normal_mem.mp hv _ (mem_rows.mp hy i))

theorem fy_rows_test (hv : x ∈ normal Q) (hh : ∀ X ∈ H, X * Y ∈ byRows Q) :
    Y *ᵥ x ∈ normal (rightDirs H) := by
  have hm : H ≤ byRows (normal (F₃ ∙ (Y *ᵥ x))) := by
    intro X hx
    apply rows_of_kill
    rw [mulVec_mulVec];exact fy_on_rows hv (hh X hx)
  have he := FyArray.reverse (right_min.mpr hm);rw [normal_normal] at he
  exact he (mem_span_singleton_self _)

section

open Hyper High FiveOuter

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}
variable {C : Finset (Set I)}

namespace FyDemand

variable (h : FyDemand a b c s P S T u g w L d C t)
include h

theorem sends (hl : hull c t ⊓ byCols P ≤ byRows B) (_he : E ⊆ s \ u)
    (hc : hull c ((s \ u) \ E) ≤ byRows B)
    (hy : Y ∈ focus b s (t ∪ s \ u)) (hx : X ∈ omitOn a S E) :
    X * Y ∈ byRows B := by
  have hh : seen a X ∩ seen b Y ⊆ t ∪ ((s \ u) \ E) := by
    intro i hi
    have hu : i ∈ t ∪ s \ u := by_contra fun hn =>
      hi.2 (mem_perp_hull.mp hy i ⟨h.scope ⟨_,hx.1,hi.1⟩,hn⟩)
    exact hu.imp_right fun h' => ⟨h',fun hn => hi.1 (mem_perp_hull.mp hx.2 _ hn)⟩
  have hp := Panel.supported_output h.formula hh
  rw [hull_union_eq] at hp
  obtain ⟨A,hA,D,hD,he⟩ := Submodule.mem_sup.mp hp
  have hu : X * Y ∈ byCols P := cols_sends h.block hx.1 Y
  have hv := h.zone.silent (hull_mono c Set.sdiff_subset hD)
  have ha : A ∈ byCols P := by simpa [← he] using sub_mem hu hv
  rw [← he]
  exact add_mem (hl ⟨hA,ha⟩) (hc hD)

theorem restricted (hb : finrank F₃ B = 2) (hl : hull c t ⊓ byCols P ≤ byRows B) :
    ∃ Y ∈ focus b s (t ∪ s \ u), Y ∈ byRows B ∧ Y ∉ focus b s t := by
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (normal_line hb).ge
  let H := focus b s (t ∪ s \ u)
  have hs : H.map (evalColumn x) ≤ normal (rightDirs (omitOn a S (s \ u))) := by
    rintro _ ⟨Y,hy,rfl⟩
    exact fy_rows_test hx (fun X hX => h.sends hl (.refl _) (by
      rw [Set.sdiff_self];exact hull_le.mpr fun _ hi => False.elim hi) hy hX)
  have hm := finrank_mono hs
  have hr : finrank F₃ (H.map (evalColumn x)) ≤ 1 := by
    have := h.f_dirs
    have hh : finrank F₃ (rightDirs (omitOn a S (s \ u)) : Lines F₃) +
        finrank F₃ (normal (rightDirs (omitOn a S (s \ u)))) = 3 := normal_dim _
    exact hm.trans (by omega)
  have hh := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hx0).trans (normal_line hb).symm)
  by_contra! hn
  have hv : H ⊓ (evalColumn x).ker ≤ focus b s t := by
    rintro Y ⟨hy,hY⟩
    apply hn Y hy
    have he := rows_of_kill (show Y *ᵥ x = 0 from hY)
    rwa [hh,normal_normal] at he
  have := finrank_mono hv;have := dim_map (evalColumn x) H;have := h.four_eq
  unfold H fyPay at *;omega

end FyDemand

end

variable {g d f g' w' : Set I} {R A B Q' : Lines F₃}
    {U J V' : Family F₃} {γ η ξ m n f' : V F₃} {W : M F₃}
variable {C : Finset (Set I)}

namespace FyDemand

variable (h : FyDemand a b c s P S T u g w L d C t)
include h

theorem remainder (hy : Y ∈ focus b s (t ∪ s \ u)) (hn : Y ∉ focus b s t) :
    ((s \ u) \ seen b Y).ncard ≤ 1 := by
  by_contra! hlarge
  obtain ⟨i,hi,hy'⟩ : ∃ i ∈ s \ u, i ∈ seen b Y := by
    by_contra! hh
    refine hn (mem_perp_hull.mpr fun j hj => by_contra fun hr => ?_)
    exact hh j ((show j ∈ t ∪ s \ u from by_contra fun he =>
      hr (mem_perp_hull.mp hy j ⟨hj.1,he⟩)).resolve_left hj.2) hr
  have hh : (s \ u) ∩ seen b Y ⊆ {i} := by
    have := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : (s \ u) ∩ seen b Y ⊆ s \ u)
    rw [show (s \ u) \ ((s \ u) ∩ seen b Y) = (s \ u) \ seen b Y by grind] at this
    have := h.f_size
    exact fun j hj => (Set.ncard_le_one (s := (s \ u) ∩ seen b Y)).mp (by omega) j hj i ⟨hi,hy'⟩
  refine hn (h.only_t hi (mem_perp_hull.mpr fun j hj => by_contra fun hr => ?_))
  have he : j ∈ t ∪ s \ u := by_contra fun he => hr (mem_perp_hull.mp hy j ⟨hj.1,he⟩)
  exact hj.2 (he.imp_right fun ha => hh ⟨ha,hr⟩)

theorem rows_left (hy : Y ∈ focus b s (t ∪ s \ u)) (hr : Y ∈ byRows B) :
    hull c ((s \ u) \ ((s \ u) \ seen b Y)) ≤ byRows B := by
  refine hull_le.mpr fun i hi => ?_
  have hi' : i ∈ seen b Y := by_contra fun hn => hi.2 ⟨hi.1,hn⟩
  obtain ⟨X,hx,hX,hu⟩ := fy_pick h.f_total hi.1
  have hh : seen a X ∩ seen b Y ⊆ {i} := by
    intro j hj
    have hu' : j ∈ t ∪ s \ u := by_contra fun hn =>
      hj.2 (mem_perp_hull.mp hy j ⟨h.scope ⟨_,hx.1,hj.1⟩,hn⟩)
    exact hu j (hu'.resolve_left fun ht => hj.1 (mem_perp_hull.mp hx.2 _ ht)) hj.1
  have he := FiveFinite.rows_send hr X
  rw [h.formula.single_test hh] at he
  exact (Submodule.smul_mem_iff _ (mul_ne_zero hX hi')).mp he

theorem rem_dirs (hn : E.ncard ≤ 1) : normal (rightDirs (omitOn a S E)) = ⊥ := by
  let J := omitOn a S E
  let Q : Lines F₃ := rightDirs J
  have hj : 4 ≤ finrank F₃ J := by
    have := read_sum a S E;have := h.dim;have := read_le a S E;unfold J omitOn;omega
  have hh : J ≤ rectangle P Q := le_inf (inf_le_left.trans h.block) (right_min.mp le_rfl)
  have he := finrank_mono hh;rw [rect_dim h.plane] at he
  have hq : finrank F₃ Q ≠ 2 := fun hq => h.shape.no_square Q hq
    ((Submodule.eq_of_le_of_finrank_le hh
      (by rw [rect_dim h.plane,hq];exact hj)).ge.trans inf_le_left)
  have := normal_dim Q
  exact Submodule.finrank_eq_zero.mp (show finrank F₃ (normal Q) = 0 by omega)

theorem impossible : False := by
  obtain ⟨B,hb,hl⟩ := h.physical_plane
  obtain ⟨Y,hy,hr,hn⟩ := h.restricted hb hl
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (normal_line hb).ge
  have hs : focus b s (t ∪ s \ u) ≤ byRows B := by
    intro Z hz
    have hd := fy_rows_test hx (fun X hX =>
      h.sends hl Set.sdiff_subset (h.rows_left hy hr) hz hX)
    rw [h.rem_dirs (h.remainder hy hn)] at hd
    have he := rows_of_kill (show Z *ᵥ x = 0 from hd)
    rwa [Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
      ((finrank_span_singleton hx0).trans (normal_line hb).symm),normal_normal] at he
  have hh := (h.caps.block' h.formula.cycle hb hs (focus_scope _ _ _)).2.1 h.pay_four
  have := Set.ncard_union_le sᶜ (t ∪ s \ u);have := h.inside;have := h.eight_t;omega

end FyDemand

end

end Lemmata.MatmulRank23.Ternary
