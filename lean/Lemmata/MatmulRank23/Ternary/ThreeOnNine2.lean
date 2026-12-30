module

public import Lemmata.MatmulRank23.Ternary.ThreeOnNine1

/-!
# Three block tests on nine positions (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem screen_product (hp : d.pivot i z m) (hj : j ∈ h.other i)
    (he : h.Screen j y) (hy : y ⬝ᵥ d.r m = 1) (n : Axis) :
    (y ⬝ᵥ d.r n) • (h.x j ᵥ* d.M₀ z m n) = d.values z n • h.x j := by
  have hh : h.x j ᵥ* d.M₀ z n m = (y ⬝ᵥ d.r n) • h.x j := h.screen_eigen hp hj he hy _
  rw [←smul_vecMul,←hh,vecMul_vecMul,d.product hp n,vecMul_smul,vecMul_one]

theorem screen_other (hp : d.pivot i z m) (hj : j ∈ h.other i)
    (he : h.Screen j y) (hy : y ⬝ᵥ d.r m = 1) (hu : d.entire y) :
    ∃ n, n ≠ m ∧ d.values z n ≠ 0 := by
  by_contra! hn
  have ht := congrArg (h.x j ᵥ* ·) (h.tile_sum z (d.r m) d.q d.shape.total)
  rw [vecMul_sum,vecMul_zero] at ht
  change ∑ n, h.x j ᵥ* d.M₀ z m n = 0 at ht
  rw [sum_eq_single_of_mem m (mem_univ _) (by
    intro n _ hv
    have hh := d.screen_product hp hj he hy n
    rw [hn n hv,zero_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left (hu n)),d.row_diag,d.pivot_value hp,one_smul] at ht
  exact h.x_ne hj.1 ht

theorem pair_double (hp : d.PairCase i z) (hj : j ∉ h.group i) (hw : d.pivot j w m) :
    ∃ n, n ≠ m ∧ d.values w n ≠ 0 := by
  have ht := h.other_flip hp.pivot.center.live.1 (show j ∈ h.other i from ⟨hw.center.live.1,hj⟩)
  obtain ⟨y,he,hr⟩ := h.screen_pivot hw (h.heavy hp.pivot.center) ht.2
  exact d.screen_other hw ht he hr (d.pair_entire hp (h.heavy hw.center) hj he)

theorem pair_negative_other (hp : d.PairCase i z) (hj : j ∈ h.other i)
    (he : h.Screen j y) (hy : y ⬝ᵥ d.r 0 = 1) (hu : d.entire y) :
    h.x j ∈ Row.eig (d.P z) (-1) := by
  have ht : h.x j ᵥ* d.H z = (y ⬝ᵥ d.r 2) • h.x j := h.screen_eigen hp.pivot hj he hy _
  have hh := d.pair_negative hp (h.x j)
  rw [ht,smul_mem_iff _ (hu 2)] at hh
  exact hh

theorem swap_entire (he : d.swap12.entire y) : d.entire y := by
  intro m
  fin_cases m
  · exact he 0
  · exact he 2
  exact he 1

theorem pair_common (hp : d.PairCase i z) (hj : j ∉ h.group i)
    (hw : d.PairCase j w ∨ d.swap12.PairCase j w) : h.x j ∈ Row.eig (d.P z) (-1) := by
  have hh : h.Heavy j := hw.elim (fun h₀ => h.heavy h₀.pivot.center)
    (fun h₀ => h.heavy h₀.pivot.center)
  obtain ⟨y,he,hr⟩ := h.screen_pivot hp.pivot hh hj
  apply d.pair_negative_other hp ⟨hh.live.1,hj⟩ he hr
  have ht := (h.other_flip hp.pivot.center.live.1 (show j ∈ h.other i from ⟨hh.live.1,hj⟩)).2
  rcases hw with hw|hw
  · exact d.pair_entire hw (h.heavy hp.pivot.center) ht he
  exact d.swap_entire (d.swap12.pair_entire hw (h.heavy hp.pivot.center) ht he)

theorem pair_swapped (hp : d.PairCase i z) (hj : j ∉ h.group i)
    (hw : d.swap12.PairCase j w) : h.x i ∈ Row.eig (d.swap12.P w) (-1) :=
  d.swap12.pair_common hw
    (h.other_flip hp.pivot.center.live.1 (show j ∈ h.other i from ⟨hw.pivot.center.live.1,hj⟩)).2
    (Or.inr (show d.swap12.swap12.PairCase i z from ⟨hp.pivot,hp.second⟩))

theorem screen_ratio (hp : d.PairCase i z) (hj : j ∈ h.other i) (he : h.Screen j y)
    (hx : h.x j ∈ Row.eig (d.P z) (-1)) :
    y ⬝ᵥ d.r 1 = -(y ⬝ᵥ d.r 0 * d.values z 1) := by
  have hu : (y ⬝ᵥ d.r 0) • d.r 1 - (y ⬝ᵥ d.r 1) • d.r 0 ∈ h.window j := by
    rw [h.on_screen he,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have ht := h.window_against hp.pivot hj hu
  rw [h.tile_sub,h.tile_smul,h.tile_smul,h.pivot_diag hp.pivot,vecMul_sub,
    vecMul_smul,vecMul_smul,vecMul_one,sub_eq_zero] at ht
  change _ • (h.x j ᵥ* d.S z) = _ at ht
  rw [d.pair_scale hp,Row.neg.mp hx,smul_smul,smul_neg,←neg_smul] at ht
  exact smul_left_injective F₃ (h.x_ne hj.1) ht.symm

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem line_intersection (hl : finrank F₃ L ≤ 2) (hx : x ∈ L) (hx' : x ∉ R) :
    finrank F₃ (L ⊓ R : Lines F₃) ≤ 1 := by
  have he : L ⊓ R < L := lt_iff_le_not_ge.mpr ⟨inf_le_left,
    (fun ht => hx' (show x ∈ L ⊓ R from ht hx).2)⟩
  have := Submodule.finrank_lt_finrank_of_lt he
  omega

theorem overlap (hc : C * C = 1) (hd : D * D = 1) (he : C * D = D * C)
    (ht : D ≠ -1) (hx : x ∈ eig D (-1)) (hx' : x ∉ eig C (-1))
    (hy : y ∈ eig C (-1)) (hn : minus C x ≠ 0) : minus D y ∈ F₃ ∙ minus C x := by
  let L : Lines F₃ := eig D (-1) ⊓ eig C (-1)
  have hl : finrank F₃ L ≤ 1 :=
    line_intersection (proper (by rw [neg_one_smul];exact ht)) hx hx'
  have hu : minus C x ∈ L := ⟨sub_mem hx (stable he.symm hx),minus_mem hc _⟩
  have hv : minus D y ∈ L := ⟨minus_mem hd _,sub_mem hy (stable he hy)⟩
  exact (line_of_mem hu hn hl).le hv

theorem same (hx : x ᵥ* X = α • x) (hy : y ᵥ* X = β • y)
    (hn : y ≠ 0) (hh : y ∈ F₃ ∙ x) : α = β := eigen_unique hn (fixed hx hh) hy

end Row

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem projected_third (hp : d.PairCase i z) (he : h.Screen i y) (hy : y ⬝ᵥ d.r 2 = 1) :
    d.X₀ i z ᵥ* d.P (d.coord 2) = -(y ⬝ᵥ d.r 0) • d.X₀ i z ∧
    d.X₀ i z ᵥ* d.S (d.coord 2) = -(y ⬝ᵥ d.r 1) • d.X₀ i z := by
  have hh := d.projected_graph hp he hy (d.coord 2)
  simpa only [d.values_coord,Pi.single_apply,show (0 : Axis) ≠ 2 by decide,
    show (1 : Axis) ≠ 2 by decide,ite_false,ite_true,neg_zero,mul_one,zero_sub] using hh

theorem pair_unique (hp : d.PairCase i z) (hw : d.PairCase j w)
    (ht : d.values z 1 = d.values w 1) : z = w := by
  apply d.values_injective
  funext n
  fin_cases n
  · exact (d.pivot_value hp.pivot).trans (d.pivot_value hw.pivot).symm
  · exact ht
  exact (d.pair_zero hp).trans (d.pair_zero hw).symm

theorem pair_same (hp : d.PairCase i z) (hj : j ∉ h.group i) (hw : d.PairCase j w) : False := by
  have hi := h.heavy hp.pivot.center
  have hk := h.heavy hw.pivot.center
  have hj' : j ∈ h.other i := ⟨hk.live.1,hj⟩
  have hi' := h.other_flip hi.live.1 hj'
  have hy := d.pair_common hp hj (Or.inl hw)
  have hx := d.pair_common hw hi'.2 (Or.inl hp)
  have hn := d.pair_minus_ne hp hk hj
  have ho := d.pair_minus_ne hw hi hi'.2
  have he : d.X₀ j w ∈ F₃ ∙ d.X₀ i z :=
    Row.overlap (d.pair_square hp) (d.pair_square hw) (d.pair_P_comm z w)
      (d.pair_positive hw) hx (d.pair_mixed hp hk hj _) hy hn
  obtain ⟨u,hu,hu'⟩ := d.entire_graph hp hn
  obtain ⟨v,hv,hv'⟩ := d.entire_graph hw ho
  obtain ⟨ha,hb⟩ := d.projected_third hp hu hu'
  obtain ⟨hc,hd⟩ := d.projected_third hw hv hv'
  have he₀ := neg_injective (Row.same ha hc ho he)
  have he₁ := neg_injective (Row.same hb hd ho he)
  have ht := d.screen_ratio hp hj' hv hy
  rw [←he₁,←he₀,d.screen_ratio hw hi' hu hx] at ht
  have hn' := d.pair_entire hp hk hj hu 0
  have hz := d.pair_unique hw hp (mul_left_cancel₀ hn' (neg_injective ht))
  exact (h.seed_off hp.pivot.toSeed hw.pivot.toSeed hj).2
    (by rw [hz];exact mem_span_singleton_self _)

theorem projected_base (hp : d.PairCase i z) (hn : d.X₀ i z ≠ 0) :
    d.X₀ i z ᵥ* d.P (d.coord 0) = -d.X₀ i z := by
  obtain ⟨y,he,hr⟩ := d.entire_graph hp hn
  have hh := (d.projected_graph hp he hr (d.coord 0)).1
  simpa only [d.values_coord,Pi.single_apply,show (2 : Axis) ≠ 0 by decide,
    ite_false,ite_true,mul_zero,sub_zero,neg_one_smul] using hh

theorem swap12_P (z : V F₃) : d.swap12.P z = -(d.values z 0 • 1 + d.P z) := by
  have he := d.total z 0
  rw [d.diag] at he
  exact eq_neg_of_add_eq_zero_right he

theorem swap12_comm (z w : V F₃) : d.P z * d.swap12.P w = d.swap12.P w * d.P z := by
  rw [d.swap12_P,mul_neg,neg_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_one,one_mul,d.pair_P_comm z w]

theorem pair_different (hp : d.PairCase i z) (hj : j ∉ h.group i)
    (hw : d.swap12.PairCase j w) : False := by
  have hi := h.heavy hp.pivot.center
  have hk := h.heavy hw.pivot.center
  have hj' : j ∈ h.other i := ⟨hk.live.1,hj⟩
  have hi' := h.other_flip hi.live.1 hj'
  have hy := d.pair_common hp hj (Or.inr hw)
  have hx := d.pair_swapped hp hj hw
  have hn := d.pair_minus_ne hp hk hj
  have ho := d.swap12.pair_minus_ne hw hi hi'.2
  have he : d.swap12.X₀ j w ∈ F₃ ∙ d.X₀ i z :=
    Row.overlap (d.pair_square hp) (d.swap12.pair_square hw) (d.swap12_comm z w)
      (d.swap12.pair_positive hw) hx (d.pair_mixed hp hk hj _) hy hn
  have ht := Row.neg.mp ((span_singleton_le_iff_mem _ _).mpr
    (Row.neg.mpr (d.projected_base hp hn)) he)
  have hh := d.swap12.projected_base hw ho
  rw [d.swap12_coord0,d.swap12_P,d.values_coord,Pi.single_eq_same,one_smul,
    vecMul_neg,vecMul_add,vecMul_one,ht,add_neg_cancel,neg_zero] at hh
  exact ho (neg_eq_zero.mp hh.symm)

theorem pair_common_impossible (hp : d.PairCase i z) (hj : j ∉ h.group i)
    (hw : h.Seed j w) (hh : d.values w 0 ≠ 0) : False := by
  have ht := d.normalize hw hh
  rcases d.pivot_cases ht with ha|ha|ha
  · exact d.pair_same hp hj ha
  · exact d.pair_different hp hj ha
  obtain ⟨n,hn,hn'⟩ := d.pair_double hp hj ht
  rw [ha.1,d.values_coord,Pi.single_apply,ite_eq_right hn] at hn'
  exact hn' rfl

theorem swap01_pair (hp : d.PairCase i z) :
    d.swap01.PairCase i ((d.values z 1)⁻¹ • z) := by
  refine ⟨d.normalize hp.pivot.toSeed hp.second,?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,show d.swap01.values z 1 = d.values z 0 from rfl,
    d.pivot_value hp.pivot,mul_one]
  exact inv_ne_zero hp.second

theorem pair_alone (hp : d.PairCase i z) (hj : j ∉ h.group i) (hk : h.Exceptional j) :
    False := by
  obtain ⟨w,hw⟩ := h.seed hk
  have hn : d.values w 0 = 0 := by
    by_contra ht
    exact d.pair_common_impossible hp hj hw ht
  have ho : d.values w 1 = 0 := by
    by_contra ht
    exact d.swap01.pair_common_impossible (d.swap01_pair hp) hj hw ht
  have ht : d.values w 2 ≠ 0 := by
    obtain ⟨n,hn'⟩ := d.values_nz hw.nz
    fin_cases n
    · exact (hn' hn).elim
    · exact (hn' ho).elim
    exact hn'
  obtain ⟨n,hn',hv⟩ := d.pair_double hp hj (d.normalize hw ht)
  rw [map_smul,Pi.smul_apply] at hv
  fin_cases n
  · exact hv (by change _ • d.values w 0 = _;rw [hn,smul_zero])
  · exact hv (by change _ • d.values w 1 = _;rw [ho,smul_zero])
  exact hn' rfl

structure Axes (i j : I) : Prop where
  first : d.Solo i
  second : d.swap01.Solo j
  off : j ∉ h.group i

theorem axes_swap (ha : d.Axes i j) : d.swap01.Axes j i := by
  refine ⟨ha.second,?_,(h.other_flip ha.first.center.live.1
    (show j ∈ h.other i from ⟨ha.second.center.live.1,ha.off⟩)).2⟩
  rw [Solo,d.swap01.swap01_coord0,d.swap01_coord1]
  exact ha.first

theorem solo_of_two (hp : d.pivot i z 0) (hj : j ∉ h.group i) (hk : h.Exceptional j) :
    z = d.coord 0 ∧ d.Solo i := by
  rcases d.pivot_cases hp with ha|ha|ha
  · exact (d.pair_alone ha hj hk).elim
  · exact (d.swap12.pair_alone ha hj hk).elim
  exact ha

theorem solo_swap (hi : d.Solo i) : d.swap12.Solo i := by
  rw [Solo,d.swap12_coord0]
  exact hi

theorem axes_of_solo (hi : d.Solo i) (hj : j ∉ h.group i) (hk : h.Exceptional j) :
    d.Axes i j ∨ d.swap12.Axes i j := by
  have hn := (h.other_flip hi.center.live.1 (show j ∈ h.other i from ⟨hk.live.1,hj⟩)).2
  obtain ⟨z,hz⟩ := h.seed hk
  obtain ⟨m,hm⟩ := d.values_nz hz.nz
  have hp := d.normalize hz hm
  fin_cases m
  · have hh := (d.solo_of_two hp hn hi.center).2
    exact ((h.seed_off hi hh hj).2 (mem_span_singleton_self _)).elim
  · have ha := (d.swap01.solo_of_two (show d.swap01.pivot j _ 0 from hp) hn hi.center).2
    exact Or.inl ⟨hi,ha,hj⟩
  have ha := (d.swap12.swap01.solo_of_two (show d.swap12.swap01.pivot j _ 0 from hp) hn hi.center).2
  exact Or.inr ⟨d.solo_swap hi,ha,hj⟩

include d in
theorem axes (hi : h.Exceptional i) (hj : j ∉ h.group i) (hk : h.Exceptional j) :
    ∃ e : Frame h, e.Axes i j := by
  rcases d.entry_cases hi with ⟨e,z,he⟩|⟨e,he⟩
  · exact (e.pair_alone he hj hk).elim
  rcases e.axes_of_solo he hj hk with ha|ha
  · exact ⟨_,ha⟩
  exact ⟨_,ha⟩

abbrev C₀ := d.P (d.coord 0)
abbrev A₀ := d.S (d.coord 0)
abbrev B₀ := d.H (d.coord 0)
abbrev H₂ := d.H (d.coord 2)

theorem val_same (m : Axis) : d.values (d.coord m) m = 1 := by
  rw [d.values_coord,Pi.single_eq_same]

theorem val_off (hmn : m ≠ n) : d.values (d.coord m) n = 0 := by
  rw [d.values_coord,Pi.single_apply,ite_eq_right hmn.symm]

theorem swap01_H (z : V F₃) : d.swap01.H z = -(d.values z 2 • 1) - d.H z :=
  d.third_row z

theorem swap01_H₂ : d.swap01.H₂ = -1 - d.H₂ := by
  rw [H₂,d.swap01_H,d.swap01_coord2,d.val_same,one_smul]

theorem solo_A (hi : d.Solo i) : d.A₀ ≠ 0 :=
  d.E_ne (d.solo_pivot hi) 1

theorem solo_B (hi : d.Solo i) : d.B₀ ≠ 0 :=
  d.E_ne (d.solo_pivot hi) 2

theorem solo_C (hi : d.Solo i) : d.C₀ ≠ 0 :=
  d.G_ne (d.solo_pivot hi) 1

theorem solo_AC (hi : d.Solo i) : d.A₀ * d.C₀ = 0 := by
  have he := d.product (d.solo_pivot hi) 1
  rw [d.val_off (show (0 : Axis) ≠ 1 by decide),zero_smul] at he
  exact he

theorem solo_BC (hi : d.Solo i) : d.B₀ * (1 + d.C₀) = 0 := by
  have he := d.product (d.solo_pivot hi) 2
  have hh := d.total (d.coord 0) 0
  rw [d.diag,d.val_same,one_smul] at hh
  rw [d.val_off (show (0 : Axis) ≠ 2 by decide),zero_smul,
    eq_neg_of_add_eq_zero_right hh,mul_neg,neg_eq_zero] at he
  exact he

theorem solo_zero (hi : d.Solo i) (x : V F₃) : x ᵥ* d.A₀ ∈ Row.eig d.C₀ 0 := by
  rw [Row.zero,vecMul_vecMul,d.solo_AC hi,vecMul_zero]

theorem solo_negative (hi : d.Solo i) (x : V F₃) : x ᵥ* d.B₀ ∈ Row.eig d.C₀ (-1) := by
  have he := congrArg (x ᵥ* ·) (d.solo_BC hi)
  rw [←vecMul_vecMul,vecMul_add,vecMul_one,vecMul_zero] at he
  exact Row.plus_zero.mp he

theorem solo_no_scalar (hi : d.Solo i) (a : F₃) : d.C₀ ≠ a • 1 := by
  intro hn
  have he := d.solo_AC hi
  rw [hn,Matrix.mul_smul,mul_one] at he
  rw [(smul_eq_zero.mp he).resolve_right (d.solo_A hi),zero_smul] at hn
  exact d.solo_C hi hn

theorem A_cube : d.A₀ * d.A₀ * d.A₀ = d.A₀ := d.cube _ _ _
theorem B_cube : d.B₀ * d.B₀ * d.B₀ = d.B₀ := d.cube _ _ _

structure Slot (i j : I) (y : V F₃) : Prop where
  center : d.Solo i
  heavy : h.Heavy j
  off : j ∉ h.group i
  screen : h.Screen j y
  first : y ⬝ᵥ d.r 0 = 1

theorem slot (hi : d.Solo i) (hj : h.Heavy j) (hn : j ∉ h.group i) : ∃ y, d.Slot i j y := by
  obtain ⟨y,he,hr⟩ := h.screen_pivot (d.solo_pivot hi) hj hn
  exact ⟨_,hi,hj,hn,he,hr⟩

theorem axes_slot (ha : d.Axes i j) : ∃ y, d.Slot i j y :=
  d.slot ha.first (h.heavy ha.second.center) ha.off

theorem slot_A (hs : d.Slot i j y) : h.x j ᵥ* d.A₀ = (y ⬝ᵥ d.r 1) • h.x j :=
  h.screen_eigen (d.solo_pivot hs.center) ⟨hs.heavy.live.1,hs.off⟩ hs.screen hs.first _

theorem slot_B (hs : d.Slot i j y) : h.x j ᵥ* d.B₀ = (y ⬝ᵥ d.r 2) • h.x j :=
  h.screen_eigen (d.solo_pivot hs.center) ⟨hs.heavy.live.1,hs.off⟩ hs.screen hs.first _

theorem slot_zero (hs : d.Slot i j y) (ha : y ⬝ᵥ d.r 1 ≠ 0) : h.x j ∈ Row.eig d.C₀ 0 := by
  have he := d.solo_zero hs.center (h.x j)
  rwa [d.slot_A hs,smul_mem_iff _ ha] at he

theorem slot_neg (hs : d.Slot i j y) (hb : y ⬝ᵥ d.r 2 ≠ 0) : h.x j ∈ Row.eig d.C₀ (-1) := by
  have he := d.solo_negative hs.center (h.x j)
  rwa [d.slot_B hs,smul_mem_iff _ hb] at he

theorem slot_one (hs : d.Slot i j y) : y ⬝ᵥ d.r 1 = 0 ∨ y ⬝ᵥ d.r 2 = 0 := by
  by_contra! hh
  exact h.x_ne hs.heavy.live.1 (Submodule.disjoint_def.mp
    (Row.disjoint (show (0 : F₃) ≠ -1 by decide)) _ (d.slot_zero hs hh.1) (d.slot_neg hs hh.2))

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem window_null (hp : h.Pivot i z r q) (hr : r ∈ h.window i) (hw : h.reading r q w = 0) :
    h.actor w (dy (h.x i) r) = 0 := by
  have he := h.pivot_floor hp (h.window_floor hr w)
  rw [h.actor_probe hp.probe,hw,zero_smul,dy,dy,zero_vecMulVec,map_zero] at he
  exact he

theorem window_vanish (hz : h.Seed i z) (hu : u ∈ h.window i)
    (hw : h.actor w (dy (h.x i) u) = 0) (hj : j ∈ h.localHits i u) :
    h.weight w j = 0 := by
  obtain ⟨D,hd,hd'⟩ := free_dual (h.seed_free hz) hj.1
  have ht := congrArg (fun X => trace (X * D)) hw
  rw [h.actor_sum,sum_mul,trace_sum,
    sum_eq_single_of_mem j (Set.mem_toFinset.mpr (h.group_sub _ hj.1)) (by
      intro k hk hk'
      rw [Matrix.smul_mul,trace_smul]
      by_cases hn : k ∈ h.group i
      · rw [hd' k hn hk',smul_zero]
      rw [h.window_kill hu ⟨Set.mem_toFinset.mp hk,hn⟩,mul_zero,zero_smul]),
    Matrix.smul_mul,trace_smul,hd,smul_eq_mul,mul_one,zero_mul,trace_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right hj.2

theorem group_columns (hp : h.Pivot i z r q) (ht : h.U (h.group i) ≤ byCols L) :
    L = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [← h.pivot_actor hp x]
  have he : h.actor z (dy x r) ∈ byCols L :=
    ht (h.actor_le hp.trim ⟨_,rfl⟩).1
  rw [Matrix.mulVec_eq_sum]
  apply Submodule.sum_mem
  intro j _
  rw [op_smul_eq_smul]
  exact smul_mem _ _ (mem_cols.mp he j)

theorem actor_one (ht : t.ncard ≤ 1) (hs : t ⊆ h.s)
    (he : ∀ j ∈ h.s, j ∉ t → h.weight w j * trace (h.b j * Y) = 0) : h.actor w Y = 0 := by
  by_cases hn : t.Nonempty
  · obtain ⟨j,hj⟩ := hn
    have hh := h.actor_sum w Y
    rw [sum_eq_single_of_mem j (Set.mem_toFinset.mpr (hs hj)) (by
      intro k hk hk'
      have hl : k ∉ t := fun ht' => hk' ((Set.ncard_le_one (s := t)).mp ht k ht' j hj)
      rw [he k (Set.mem_toFinset.mp hk) hl,zero_smul])] at hh
    have hv := h.block_zero (h.actor_block w Y)
    rw [hh,smul_mulVec] at hv
    rw [hh,(smul_eq_zero.mp hv).resolve_right (h.x_ne (hs hj)),zero_smul]
  rw [h.actor_sum]
  exact sum_eq_zero fun j hj => by
    rw [he j (Set.mem_toFinset.mp hj) (fun ht => hn ⟨j,ht⟩),zero_smul]

theorem window_miss (hp : h.Pivot i z r q) (hr : r ∈ h.window i) (hu : u ∈ h.window i)
    (hw : h.reading r q w = 0) (hh : h.localHits i u ∪ h.localHits i r ⊂ h.group i) :
    h.actor w (dy (h.x i) u) = 0 := by
  have ht := Set.ncard_lt_ncard hh
  rw [hp.center.size] at ht
  have hv := Set.ncard_sdiff_add_ncard (h.localHits i u) (h.localHits i r)
  have he := h.window_hits hp.center.live hr (h.proj_nonzero (h.pivot_onto hp))
  apply h.actor_one (t := h.localHits i u \ h.localHits i r) (by omega)
    (fun j hj => h.group_sub _ hj.1.1)
  intro j hj hn
  by_cases hm : j ∈ h.group i
  · by_cases hk : j ∈ seen h.b (dy (h.x i) u)
    · have h₀ : j ∈ h.localHits i r := by
        by_contra ht'
        exact hn ⟨⟨hm,hk⟩,ht'⟩
      rw [h.window_vanish hp.toSeed hr (h.window_null hp hr hw) h₀,zero_mul]
    rw [show trace (h.b j * dy (h.x i) u) = 0 from not_ne_iff.mp hk,mul_zero]
  rw [h.window_kill hu ⟨hj,hm⟩,mul_zero]

def inside (i : I) (u : V F₃) (L : Lines F₃) :=
  ∀ k ∉ h.s, k ∈ seen h.b (dy (h.x i) u) → h.a k ∈ byCols L

theorem window_space (hp : h.Pivot i z r q) (hr : r ∈ h.window i) (hu : u ∈ h.window i)
    (hw : h.reading r q w = 0) (hl : L ≠ ⊤) (hx : h.x i ∈ L)
    (ha : h.inside i r L) (hb : h.inside i u L) : h.actor w (dy (h.x i) u) = 0 := by
  apply h.window_miss hp hr hu hw
  refine ⟨Set.union_subset Set.inter_subset_left Set.inter_subset_left,fun hh => ?_⟩
  apply hl
  apply h.group_columns hp
  apply hull_le.mpr
  intro j hj
  rcases hh hj with hj'|hj'
  · exact h.window_select hp.center.live hu hx hj hj'.2 hb
  exact h.window_select hp.center.live hr hx hj hj'.2 ha

theorem inside_mono (he : h.inside i u L) (hl : L ≤ R) : h.inside i u R := by
  intro k hk hk'
  exact mem_cols.mpr fun m => hl (mem_cols.mp (he _ hk hk') m)

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem inside_of (ht : ∀ m, u ⬝ᵥ d.p m ≠ 0 → ∀ k ∈ d.picks m (h.x i), d.middle m k ∈ L) :
    h.inside i u L := by
  intro k hk hk'
  obtain ⟨m,hm,hk₀⟩ := d.selected hk hk'
  exact d.row_mem hk₀.1 (ht m hm k hk₀)

theorem inside_basis (hb : d.basisAt m (h.x i)) : h.inside i (d.r m) (F₃ ∙ h.x i) := by
  intro k hk hk'
  obtain ⟨n,hn,hk'⟩ := d.selected hk hk'
  have he : m = n := by by_contra ht;exact hn (d.off ht)
  subst n
  exact d.basis_row hb hk'

abbrev other_column (y : V F₃) := d.r 2 - (y ⬝ᵥ d.r 2) • d.r 0

theorem slot_other (hs : d.Slot i j y) : d.other_column y ∈ h.window j := by
  rw [h.on_screen hs.screen,other_column,dotProduct_sub,dotProduct_smul,
    hs.first,smul_eq_mul,mul_one,sub_self]

theorem slot_pick_neg (hs : d.Slot i j y) (hb : y ⬝ᵥ d.r 2 ≠ 0)
    (hk : k ∈ d.picks 2 (h.x j)) : d.middle 2 k ∈ Row.eig d.C₀ (-1) := by
  have he := d.solo_negative hs.center (d.middle 2 k)
  rw [show d.middle 2 k ᵥ* d.B₀ = _ from d.picked_eigen hk (d.slot_B hs),
    smul_mem_iff _ hb] at he
  exact he

theorem slot_space (hs : d.Slot i j y) :
    ∃ L, L ≠ ⊤ ∧ h.x j ∈ L ∧ h.inside j (d.other_column y) L := by
  by_cases hn : y ⬝ᵥ d.r 2 = 0
  · have he := d.slot_B hs
    rw [hn] at he
    have hh : Row.eig d.B₀ 0 ≠ ⊤ := by
      intro ht
      have hh := Row.proper (show d.B₀ ≠ (0 : F₃) • 1 by rw [zero_smul];exact d.solo_B hs.center)
      rw [ht,finrank_top,dimV] at hh
      omega
    refine ⟨_,hh,Row.mem.mpr he,?_⟩
    rw [other_column,hn,zero_smul,sub_zero]
    apply d.inside_of
    intro m hm
    have ht : 2 = m := by by_contra ht;exact hm (d.off ht)
    subst m
    exact fun k hk => Row.mem.mpr (d.picked_eigen hk he)
  have he := d.slot_neg hs hn
  have hh : Row.eig d.C₀ (-1) ≠ ⊤ := by
    intro ht
    have hh := Row.proper (d.solo_no_scalar hs.center (-1))
    rw [ht,finrank_top,dimV] at hh
    omega
  refine ⟨_,hh,he,?_⟩
  apply d.inside_of
  intro m hm
  fin_cases m
  · exact fun k hk => Row.mem.mpr (d.picked_eigen hk (Row.mem.mp he))
  · change d.other_column y ⬝ᵥ d.p 1 ≠ 0 at hm
    rw [other_column,sub_dotProduct,smul_dotProduct,d.off (show (2 : Axis) ≠ 1 by decide),
      d.off (show (0 : Axis) ≠ 1 by decide),smul_zero,sub_self] at hm
    exact (hm rfl).elim
  exact fun k hk => d.slot_pick_neg hs hn hk

theorem slot_miss (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0) :
    h.actor (d.coord 2) (dy (h.x j) (d.other_column y)) = 0 := by
  have hp := d.swap01.solo_pivot ha.second
  rw [d.swap01_coord0] at hp
  have hr : d.r 1 ∈ h.window j := (h.on_screen hs.screen).mpr hn
  have hh : d.pivot j (d.coord 1) 1 := hp
  have hb := d.axis_basis hh hr
  obtain ⟨L,hl,hx,he⟩ := d.slot_space hs
  have hw : h.reading (d.r 1) (d.q 1) (d.coord 2) = 0 := d.val_off (by decide)
  exact h.window_space hh hr (d.slot_other hs) hw hl hx
    (h.inside_mono (d.inside_basis hb) ((span_singleton_le_iff_mem _ _).mpr hx)) he

theorem slot_miss_row (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0)
    (m : Axis) : h.x j ᵥ* d.M₀ (d.coord 2) 2 m =
      (y ⬝ᵥ d.r 2) • (h.x j ᵥ* d.M₀ (d.coord 2) 0 m) := by
  have he := h.tile_row (h.x j) (d.coord 2) (d.other_column y) (d.q m)
  rw [d.slot_miss ha hs hn,zero_mulVec,other_column,h.tile_sub,h.tile_smul,
    vecMul_sub,vecMul_smul,sub_eq_zero] at he
  exact he

theorem slot_miss_H (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0) :
    h.x j ∈ Row.eig d.H₂ 0 := by
  have he := d.slot_miss_row ha hs hn 0
  rw [d.row_diag,d.val_off (show (2 : Axis) ≠ 0 by decide),zero_smul,smul_zero] at he
  exact Row.zero.mpr he

theorem slot_miss_B (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0) :
    y ⬝ᵥ d.r 2 ≠ 0 := by
  intro hh
  have he := d.slot_miss_row ha hs hn 1
  have ht := Row.zero.mp (d.slot_miss_H ha hs hn)
  rw [d.third_row,d.val_same,one_smul,vecMul_sub,vecMul_neg,vecMul_one,ht,
    sub_zero,hh,zero_smul,neg_eq_zero] at he
  exact h.x_ne hs.heavy.live.1 he

theorem picked_dim (hj : h.Heavy j) (hmn : m ≠ n) (hb : d.basisAt m (h.x j))
    (hx : h.x j ∈ L) (hh : ∀ k ∈ d.picks n (h.x j), d.middle n k ∈ L) :
    2 ≤ finrank F₃ L := by
  by_contra! ht
  have hn := h.x_ne hj.live.1
  have he := line_of_mem hx hn (show finrank F₃ L ≤ 1 by omega)
  exact d.two_axis hj.live hj.width hmn hb (d.picks_small hn fun k hk => he.le (hh k hk))

theorem slot_miss_basis (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0) :
    d.basisAt 1 (h.x j) := by
  have hp := d.swap01.solo_pivot ha.second
  rw [d.swap01_coord0] at hp
  exact d.axis_basis (show d.pivot j (d.coord 1) 1 from hp) ((h.on_screen hs.screen).mpr hn)

theorem slot_plane_H (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0) :
    2 ≤ finrank F₃ (Row.eig d.H₂ 0) := by
  have he := d.slot_miss_H ha hs hn
  apply d.picked_dim hs.heavy (show (1 : Axis) ≠ 2 by decide) (d.slot_miss_basis ha hs hn) he
  exact fun _ hk => Row.mem.mpr (d.picked_eigen hk (Row.mem.mp he))

theorem slot_plane_C (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0) :
    2 ≤ finrank F₃ (Row.eig d.C₀ (-1)) := by
  have hb := d.slot_miss_B ha hs hn
  apply d.picked_dim hs.heavy (show (1 : Axis) ≠ 2 by decide) (d.slot_miss_basis ha hs hn)
    (d.slot_neg hs hb)
  exact fun _ hk => d.slot_pick_neg hs hb hk

theorem no_double_miss (ha : d.Axes i j) (hs : d.Slot i j y) (hn : y ⬝ᵥ d.r 1 = 0)
    (ht : d.swap01.Slot j i x) : x ⬝ᵥ d.r 0 ≠ 0 := by
  intro hh
  have hv := d.swap01.slot_plane_H (d.axes_swap ha) ht hh
  rw [d.swap01_H₂] at hv
  have he : Row.eig (-1 - d.H₂) 0 ≤ Row.eig d.H₂ (-1) := by
    intro u hu
    rw [Row.zero,vecMul_sub,vecMul_neg,vecMul_one,sub_eq_zero] at hu
    exact Row.neg.mpr hu.symm
  have := hv.trans (finrank_mono he)
  have := d.slot_plane_H ha hs hn
  have := Row.bound d.H₂ (show (0 : F₃) ≠ -1 by decide)
  omega

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem in_rows (X : M F₃) (x : V F₃) : x ᵥ* X ∈ rPart X := ⟨x,rfl⟩

theorem row_rank (hx : X ≠ 0) : 1 ≤ finrank F₃ (rPart X) := by
  by_contra! hh
  have he : rPart X = ⊥ := finrank_eq_zero.mp (by omega)
  apply hx
  apply Matrix.vecMul_injective
  funext x
  change x ᵥ* X = x ᵥ* 0
  have ht := in_rows X x
  rw [he,mem_bot] at ht
  rw [ht,vecMul_zero]

theorem in_eig_rows (hx : x ∈ eig X α) (ha : α ≠ 0) : x ∈ rPart X := by
  apply (smul_mem_iff _ ha).mp
  rw [← mem.mp hx]
  exact in_rows _ _

theorem rows_zero (he : X * Y = 0) : rPart X ≤ eig Y 0 := by
  rintro _ ⟨v,rfl⟩
  rw [zero,vecMulLinear_apply,vecMul_vecMul,he,vecMul_zero]

theorem plus_ker (C : M F₃) : (1 + C).vecMulLinear.ker = eig C (-1) := by
  ext x
  rw [LinearMap.mem_ker,vecMulLinear_apply,vecMul_add,vecMul_one]
  exact plus_zero

theorem plus_dim (C : M F₃) : finrank F₃ (rPart (1 + C)) + finrank F₃ (eig C (-1)) = 3 := by
  rw [←plus_ker]
  exact (1 + C).vecMulLinear.finrank_range_add_finrank_ker.trans dimV

theorem zero_plus (C : M F₃) : eig C 0 ≤ rPart (1 + C) := by
  intro x hx
  exact ⟨x,by rw [vecMulLinear_apply,vecMul_add,vecMul_one,zero.mp hx,add_zero]⟩

theorem plus_row (C : M F₃) (x : V F₃) : plus C x ∈ rPart (1 + C) := by
  have he := in_rows (1 + C) x
  rw [vecMul_add,vecMul_one] at he
  exact he

theorem cube_second (he : X * X * X = X) (hx : x ∈ rPart X) : x ᵥ* X ᵥ* X = x := by
  obtain ⟨y,rfl⟩ := hx
  rw [vecMulLinear_apply,vecMul_vecMul,vecMul_vecMul,←mul_assoc,he]

end Row

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem basis_line (hx : x ≠ 0) (he : x ∈ rPart (h.tile z (d.r m) v))
    (hl : finrank F₃ (rPart (h.tile z (d.r m) v)) ≤ 1) : d.basisAt m x := by
  let X := h.tile z (d.r m) v
  have hh : rPart X = F₃ ∙ x := line_of_mem he hx hl
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (hh.le (Row.in_rows X x))
  have hn : a ≠ 0 := by
    intro ht
    have hu := Row.cube_second (d.cube m z v) he
    change x ᵥ* X ᵥ* X = x at hu
    rw [←ha,ht,zero_smul,zero_vecMul] at hu
    exact hx hu.symm
  exact d.simple hx ha.symm fun _ hy => hh.le (Row.in_eig_rows (Row.mem.mpr hy) hn)

theorem no_zero_line (hi : d.Solo i) (hj : h.Heavy j)
    (hx : h.x j ∈ Row.eig d.C₀ 0) (hl : finrank F₃ (Row.eig d.C₀ 0) ≤ 1) : False := by
  have hn := h.x_ne hj.live.1
  have ha : d.basisAt 0 (h.x j) := d.simple hn (Row.mem.mp hx)
    fun _ hy => (line_of_mem hx hn hl).le (Row.mem.mpr hy)
  have he : rPart d.A₀ = Row.eig d.C₀ 0 := eq_of_le_of_finrank_le
    (Row.rows_zero (d.solo_AC hi)) (hl.trans (Row.row_rank (d.solo_A hi)))
  have hb : d.basisAt 1 (h.x j) :=
    d.basis_line hn (show h.x j ∈ rPart d.A₀ from he.ge hx)
      (show finrank F₃ (rPart d.A₀) ≤ 1 from by rw [he];exact hl)
  exact d.two_axis hj.live hj.width (show (0 : Axis) ≠ 1 by decide) ha hb

theorem solo_third (hi : d.Solo i) (hr : d.r 2 ∈ h.window i) :
    Row.plus d.C₀ (h.x i ᵥ* d.H₂) = -h.x i := by
  obtain ⟨y,he⟩ := h.screen (h.heavy hi.center)
  obtain ⟨v,hv⟩ := d.graph (d.solo_pivot hi) he (d.coord 2)
  have ht := hv.third
  rw [d.val_same,one_smul,(h.on_screen he).mp hr,zero_smul,sub_eq_zero] at ht
  exact ht.symm

theorem solo_third_row (hi : d.Solo i) (hr : d.r 2 ∈ h.window i) :
    h.x i ∈ rPart (1 + d.C₀) := by
  have he := Row.plus_row d.C₀ (h.x i ᵥ* d.H₂)
  rw [d.solo_third hi hr,neg_mem_iff] at he
  exact he

theorem solo_not_plane (hi : d.Solo i) (hr : d.r 2 ∈ h.window i) :
    finrank F₃ (Row.eig d.C₀ (-1)) ≤ 1 := by
  by_contra! hh
  have hl : finrank F₃ (rPart (1 + d.C₀)) ≤ 1 := by
    have := Row.plus_dim d.C₀
    omega
  have he : Row.eig d.C₀ 0 = rPart (1 + d.C₀) := eq_of_le_of_finrank_le
    (Row.zero_plus _) (hl.trans ((Row.row_rank (d.solo_A hi)).trans
      (finrank_mono (Row.rows_zero (d.solo_AC hi)))))
  exact d.no_zero_line hi (h.heavy hi.center) (he.ge (d.solo_third_row hi hr))
    (by rw [he];exact hl)

theorem no_miss (ha : d.Axes i j) (hs : d.Slot i j y) : y ⬝ᵥ d.r 1 ≠ 0 := by
  intro hn
  obtain ⟨x,hx⟩ := d.swap01.axes_slot (d.axes_swap ha)
  have he := d.no_double_miss ha hs hn hx
  have ht : x ⬝ᵥ d.r 2 = 0 := (d.swap01.slot_one hx).resolve_left he
  have hr : d.r 2 ∈ h.window i := (h.on_screen hx.screen).mpr ht
  have := d.solo_not_plane ha.first hr
  have := d.slot_plane_C ha hs hn
  omega

theorem axes_third (ha : d.Axes i j) : d.r 2 ∈ h.window j := by
  obtain ⟨y,hy⟩ := d.axes_slot ha
  exact (h.on_screen hy.screen).mpr ((d.slot_one hy).resolve_left (d.no_miss ha hy))

theorem axes_zero (ha : d.Axes i j) : h.x j ∈ Row.eig d.C₀ 0 := by
  obtain ⟨y,hy⟩ := d.axes_slot ha
  exact d.slot_zero hy (d.no_miss ha hy)

theorem axes_B (ha : d.Axes i j) : h.x j ᵥ* d.B₀ = 0 := by
  obtain ⟨y,hy⟩ := d.axes_slot ha
  rw [d.slot_B hy,(d.slot_one hy).resolve_left (d.no_miss ha hy),zero_smul]

theorem axes_third_first (ha : d.Axes i j) : d.r 2 ∈ h.window i :=
  d.swap01.axes_third (d.axes_swap ha)

theorem axes_width (ha : d.Axes i j) : 2 ≤ finrank F₃ (Row.eig d.C₀ 0) := by
  by_contra! hh
  exact d.no_zero_line ha.first (h.heavy ha.second.center) (d.axes_zero ha) (by omega)

theorem axes_neg_dim (ha : d.Axes i j) : finrank F₃ (Row.eig d.C₀ (-1)) ≤ 1 :=
  d.solo_not_plane ha.first (d.axes_third_first ha)

theorem axes_negative (ha : d.Axes i j) :
    h.x i ᵥ* d.B₀ ∈ Row.eig d.C₀ (-1) := d.solo_negative ha.first _

theorem axes_nonzero (ha : d.Axes i j) : h.x i ᵥ* d.B₀ ≠ 0 :=
  h.window_inner (d.solo_pivot ha.first) (d.axes_third_first ha) (d.r_ne 2)

theorem axes_kernel (ha : d.Axes i j) : Row.eig d.C₀ 0 = rPart (1 + d.C₀) := by
  have he := d.axes_width ha
  have hn := d.axes_nonzero ha
  have ht := line_of_mem (d.axes_negative ha) hn (d.axes_neg_dim ha)
  have := Row.plus_dim d.C₀
  rw [ht,finrank_span_singleton hn] at this
  exact eq_of_le_of_finrank_le (Row.zero_plus _) (Nat.le_of_succ_le_succ (this.le.trans (Nat.succ_le_succ he)))

theorem axes_center (ha : d.Axes i j) : h.x i ∈ Row.eig d.C₀ 0 :=
  (d.axes_kernel ha).ge (d.solo_third_row ha.first (d.axes_third_first ha))

theorem axes_tail (ha : d.Axes i j) :
    h.x i ᵥ* d.H₂ + h.x i ∈ F₃ ∙ (h.x i ᵥ* d.B₀) := by
  have he := d.solo_third ha.first (d.axes_third_first ha)
  apply (line_of_mem (d.axes_negative ha) (d.axes_nonzero ha) (d.axes_neg_dim ha)).le
  rw [← Row.plus_zero,Row.plus_add,he,Row.plus,Row.zero.mp (d.axes_center ha),
    add_zero,neg_add_cancel]

theorem axes_many (ha : d.Axes i j) : 2 ≤ (d.picks 2 (h.x i)).ncard := by
  by_contra! hh
  have hn := h.x_ne ha.first.center.live.1
  have he : d.basisAt 2 (h.x i) := by
    have := (Set.ncard_pos (s := d.picks 2 (h.x i))).mpr (d.picks_some _ hn)
    unfold basisAt
    omega
  obtain ⟨a,ht⟩ := d.basis_eigen he hn (d.coord 0) (d.q 0)
  change h.x i ᵥ* d.B₀ = a • h.x i at ht
  have hv := d.axes_negative ha
  have hl := d.axes_center ha
  have hx : h.x i ᵥ* d.B₀ ∈ Row.eig d.C₀ 0 := by rw [ht];exact smul_mem _ _ hl
  exact d.axes_nonzero ha (Submodule.disjoint_def.mp
    (Row.disjoint (show (0 : F₃) ≠ -1 by decide)) _ hx hv)

theorem swap01_picks (x : V F₃) : d.swap01.picks 2 x = d.picks 2 x := rfl
theorem swap01_col (k : I) : d.swap01.col 2 k = d.col 2 k := rfl

theorem axes_overlap (ha : d.Axes i j) :
    ∃ k ∈ d.picks 2 (h.x i), k ∈ d.picks 2 (h.x j) := by
  by_contra! hn
  have hd : Disjoint (d.picks 2 (h.x i)) (d.picks 2 (h.x j)) :=
    Set.disjoint_left.mpr fun k hk => hn k hk
  have he : d.picks 2 (h.x i) ∪ d.picks 2 (h.x j) ⊆ d.ring 2 :=
    Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have ht := Set.ncard_le_ncard he
  rw [Set.ncard_union_eq hd,d.ring_size] at ht
  have hl := d.swap01.axes_many (d.axes_swap ha)
  rw [d.swap01_picks] at hl
  have := d.axes_many ha
  omega

theorem col_hit (hk : k ∈ d.picks m x) (he : x ᵥ* h.tile z (d.r m) v = α • x) :
    h.tile z (d.r m) v *ᵥ d.col m k = α • d.col m k := by
  obtain ⟨a,ha⟩ := d.col_eigen hk.1 z v
  have ht := congrArg (· ⬝ᵥ d.col m k) he
  rw [←dotProduct_mulVec,ha,dotProduct_smul,smul_dotProduct α,smul_eq_mul,smul_eq_mul] at ht
  rw [ha,mul_right_cancel₀ (d.picked hk) ht]

theorem axes_kill (ha : d.Axes i j) (hk : k ∈ d.picks 2 (h.x j)) :
    d.B₀ *ᵥ d.col 2 k = 0 := by
  have he : h.x j ᵥ* d.B₀ = (0 : F₃) • h.x j := by rw [d.axes_B ha,zero_smul]
  exact (d.col_hit hk he).trans (zero_smul _ _)

theorem axes_value (ha : d.Axes i j) (hk : k ∈ d.picks 2 (h.x i))
    (hl : k ∈ d.picks 2 (h.x j)) : d.H₂ *ᵥ d.col 2 k = -d.col 2 k := by
  obtain ⟨a,ha'⟩ := d.col_eigen hk.1 (d.coord 2) (d.q 0)
  change d.H₂ *ᵥ d.col 2 k = a • d.col 2 k at ha'
  obtain ⟨b,hb⟩ := mem_span_singleton.mp (d.axes_tail ha)
  have he := congrArg (· ⬝ᵥ d.col 2 k) hb
  rw [smul_dotProduct,←dotProduct_mulVec,d.axes_kill ha hl,dotProduct_zero,smul_zero,
    add_dotProduct,←dotProduct_mulVec,ha',dotProduct_smul] at he
  have ht := eq_neg_of_add_eq_zero_left he.symm
  rw [←neg_one_smul F₃] at ht
  rw [ha',smul_left_injective F₃ (d.picked hk) ht,neg_one_smul]

theorem axes_impossible (ha : d.Axes i j) : False := by
  obtain ⟨k,hk,hl⟩ := d.axes_overlap ha
  have he := d.swap01.axes_value (d.axes_swap ha)
    (show k ∈ d.swap01.picks 2 (h.x j) from hl) hk
  rw [d.swap01_col,d.swap01_H₂,sub_mulVec,neg_mulVec,one_mulVec,
    d.axes_value ha hk hl,sub_self] at he
  exact d.col_ne hk.1 (neg_eq_zero.mp he.symm)

theorem alone (h : Board I) (hi : h.Exceptional i) (hj : j ∉ h.group i) : ¬ h.Exceptional j := by
  intro hk
  obtain ⟨d⟩ := h.to_frame
  obtain ⟨e,he⟩ := d.axes hi hj hk
  exact e.axes_impossible he

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Column (i j : I) (X : M F₃) : Prop where
  mem : X ∈ h.B (h.group j)
  span : h.B (h.group j) ≤ h.B (h.group i) ⊔ F₃ ∙ X

theorem trio_width (ht : h.Trio i j k l) :
    h.dimB (h.group i ∪ h.group j) ≤ (h.group j).ncard + 2 := by
  have he : h.G (h.outer (h.group i ∪ h.group j)) ≤ h.G (h.group k ∪ h.group l) := by
    refine hull_le.mpr fun m hm => ?_
    by_cases hn : h.w m = 0
    · rw [product,hn,dy,vecMulVec_zero]
      exact zero_mem _
    have hl := (h.trio_cover ht).le (show m ∈ h.light from ⟨hm.1,hn⟩)
    rcases hl with ha|ha|ha
    · exact (hm.2 (Or.inl ha)).elim
    · exact (hm.2 (Or.inr ha)).elim
    exact mem_hull _ ha
  have hh : h.dimG (h.outer (h.group i ∪ h.group j)) ≤
      h.dimG (h.group k) + h.dimG (h.group l) :=
    (finrank_mono he).trans (width_union _ _ _)
  rw [h.group_rank,h.group_rank,ht.second.dim,ht.third.dim] at hh
  have hv := h.exact_at h.rank4 (Set.union_subset (h.group_sub i) (h.group_sub j))
  rw [Set.ncard_union_eq (h.group_disjoint ht.diff.ba),ht.center.size] at hv
  omega

theorem column_of (ht : h.Trio i j k l) (hn : (h.group j).ncard ≤ 2) :
    ∃ X, h.Column i j X := by
  by_cases hh : h.B (h.group j) ≤ h.B (h.group i)
  · exact ⟨0,zero_mem _,hh.trans le_sup_left⟩
  obtain ⟨X,hx,hx'⟩ := Set.not_subset.mp hh
  refine ⟨X,hx,?_⟩
  have he : X ≠ 0 := by intro h₀;exact hx' (h₀ ▸ zero_mem _)
  have hl : h.B (h.group i) ⊔ F₃ ∙ X ≤ h.B (h.group i ∪ h.group j) :=
    sup_le (hull_mono _ Set.subset_union_left)
      ((span_singleton_le_iff_mem _ _).mpr (hull_mono _ Set.subset_union_right hx))
  have hd := finrank_sup_add_finrank_inf_eq (h.B (h.group i)) (F₃ ∙ X)
  rw [((disjoint_span_singleton' he).mpr hx').eq_bot,finrank_bot,add_zero,
    finrank_span_singleton he] at hd
  refine (hull_mono h.b Set.subset_union_right).trans (eq_of_le_of_finrank_le hl ?_).ge
  rw [hd]
  change h.dimB (h.group i ∪ h.group j) ≤ h.dimB (h.group i) + 1
  have := h.trio_width ht
  rw [ht.center.width]
  omega

theorem column_one (ht : h.Trio i j k l) (hn : (h.group j).ncard = 1) :
    h.B (h.group j) ≤ h.B (h.group i) := by
  have he : h.B (h.group i) = h.B (h.group i ∪ h.group j) := by
    refine eq_of_le_of_finrank_le (hull_mono _ Set.subset_union_left) ?_
    change h.dimB (h.group i ∪ h.group j) ≤ h.dimB (h.group i)
    have := h.trio_width ht
    rw [ht.center.width]
    omega
  exact (hull_mono _ Set.subset_union_right).trans he.ge

theorem regular_zero (hi : h.Regular i) (hz : h.weight z i = 0) (hj : j ∈ h.group i) :
    h.weight z j = 0 := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp ((h.regular_line hi).le (h.mem_D hj))
  rw [weight,←ha,smul_dotProduct]
  exact (congrArg (a • ·) hz).trans (smul_zero _)

theorem regular_factor (hi : h.Regular i) :
    ∃ f : I → F₃, ∀ j ∈ h.group i, ∀ z, h.weight z j = h.weight z i * f j := by
  have he : ∀ j, ∃ a : F₃, j ∈ h.group i → h.w j = a • h.w i := by
    intro j
    by_cases hj : j ∈ h.group i
    · obtain ⟨a,ha⟩ := mem_span_singleton.mp ((h.regular_line hi).le (h.mem_D hj))
      exact ⟨a,fun _ => ha.symm⟩
    exact ⟨0,fun h₀ => (hj h₀).elim⟩
  choose f hf using he
  refine ⟨f,fun j hj z => ?_⟩
  rw [weight,hf j hj,smul_dotProduct,smul_eq_mul,mul_comm]

structure Uneven (i j k l : I) : Prop where
  trio : h.Trio i j k l
  big : (h.group j).ncard = 3
  pair : (h.group k).ncard = 2
  small : (h.group l).ncard = 1

structure Even (i j k l : I) : Prop where
  trio : h.Trio i j k l
  a : (h.group j).ncard = 2
  b : (h.group k).ncard = 2
  c : (h.group l).ncard = 2

theorem last_cases (hi : h.Exceptional i) :
    ∃ j k l, h.Even i j k l ∨ h.Uneven i j k l := by
  obtain ⟨j,k,l,ht⟩ := h.trio_of hi (fun _ hj => Frame.alone h hi hj)
  obtain ⟨a,b,c,h₀,h₁,h₂⟩ := h.trio_cases ht
  exact ⟨a,b,c,h₂.imp (fun hh => ⟨h₀,hh.1,h₁,hh.2⟩) (fun hh => ⟨h₀,hh.1,h₁,hh.2⟩)⟩

theorem even_left (ht : h.Even i j k l) : h.Even i k j l :=
  ⟨h.trio_left ht.trio,ht.b,ht.a,ht.c⟩

theorem even_right (ht : h.Even i j k l) : h.Even i j l k :=
  ⟨h.trio_right ht.trio,ht.a,ht.c,ht.b⟩

theorem uneven_heavy (ht : h.Uneven i j k l) : h.Heavy j :=
  h.heavy_regular ht.trio.first ht.big

theorem uneven_one (ht : h.Uneven i j k l) : h.B (h.group l) ≤ h.B (h.group i) :=
  h.column_one (h.trio_left (h.trio_right ht.trio)) ht.small

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

abbrev project (z : V F₃) (m : Axis) (X : M F₃) :=
  d.r m ᵥ* X - d.M₀ z m 0 *ᵥ (d.r 0 ᵥ* X)

abbrev residue (z w : V F₃) (m n : Axis) :=
  d.M₀ w m n - d.M₀ z m 0 * d.M₀ w 0 n

def part (z w : V F₃) (m n : Axis) (U : Set I) :=
  ∑ j ∈ U.toFinset, h.weight w j • dy (d.project z m (h.b j)) (h.a j *ᵥ d.q n)

theorem project_zero (hp : d.pivot i z 0) (hx : X ∈ h.B (h.group i)) (m : Axis) :
    d.project z m X = 0 := by
  rw [project,h.pivot_col hp hx,sub_self]

theorem project_factor (hp : d.pivot i z 0) (hc : h.Column i j X) :
    ∃ b : I → F₃, ∀ k ∈ h.group j, ∀ m, d.project z m (h.b k) = b k • d.project z m X := by
  have he : ∀ k, ∃ a : F₃, k ∈ h.group j → ∀ m, d.project z m (h.b k) = a • d.project z m X := by
    intro k
    by_cases hk : k ∈ h.group j
    · obtain ⟨Y,hy,Z,hz,hk'⟩ := Submodule.mem_sup.mp (hc.span (mem_hull _ hk))
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
      refine ⟨a,fun _ m => ?_⟩
      rw [←hk',project,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,
        mulVec_add,mulVec_smul,h.pivot_col hp hy,project,smul_sub]
      abel
    exact ⟨0,fun h₀ => (hk h₀).elim⟩
  choose b hb using he
  exact ⟨_,hb⟩

theorem residue_sum (z w : V F₃) (m n : Axis) :
    d.residue z w m n = d.part z w m n h.s := by
  unfold residue part
  change slice _ _ _ _ _ _ _ - d.M₀ z m 0 * slice _ _ _ _ _ _ _ = _
  rw [slice,slice,Matrix.mul_sum,←Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h.section_eval,Matrix.mul_smul,←smul_sub,dy,mul_vecMulVec]
  simp only [Board.weight,dy,project,sub_vecMulVec]

theorem part_reg (hp : d.pivot i z 0) (hj : h.Regular j) (hc : h.Column i j X) :
    ∃ a : Axis → V F₃, ∀ w m n,
    d.part z w m n (h.group j) = h.weight w j • dy (d.project z m X) (a n) := by
  obtain ⟨b,hb⟩ := d.project_factor hp hc
  obtain ⟨f,hf⟩ := h.regular_factor hj
  refine ⟨fun n => ∑ k ∈ (h.group j).toFinset, (f k * b k) • (h.a k *ᵥ d.q n),?_⟩
  intro w m n
  rw [part,Cp.dy_sum,Finset.smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Set.mem_toFinset.mp hk
  rw [hf k hk' w,hb k hk' m,dy,smul_vecMulVec]
  simp only [dy,vecMulVec_smul,smul_smul,mul_assoc]

theorem part_base (hp : d.pivot i z 0) {U : Set I} (hu : h.B U ≤ h.B (h.group i))
    (w : V F₃) (m n : Axis) : d.part z w m n U = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [d.project_zero hp (hu (mem_hull _ (Set.mem_toFinset.mp hj))),dy,zero_vecMulVec,smul_zero]

theorem part_zero (hj : h.Regular j) (hw : h.weight w j = 0)
    (z : V F₃) (m n : Axis) : d.part z w m n (h.group j) = 0 := by
  refine sum_eq_zero fun k hk => ?_
  rw [h.regular_zero hj hw (Set.mem_toFinset.mp hk),zero_smul]

theorem part_union (z w : V F₃) (m n : Axis) {U V : Set I} (hu : Disjoint U V) :
    d.part z w m n (U ∪ V) = d.part z w m n U + d.part z w m n V := by
  unfold part
  rw [Set.toFinset_union,Finset.sum_union]
  exact Set.disjoint_toFinset.mpr hu

theorem residue_light (z w : V F₃) (m n : Axis) :
    d.residue z w m n = d.part z w m n h.light := by
  rw [d.residue_sum,part,part]
  symm
  refine sum_subset (Set.toFinset_subset_toFinset.mpr h.light_sub) fun j hj hj' => ?_
  have he : h.w j = 0 := by
    by_contra ht
    exact hj' (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hj,ht⟩)
  rw [Board.weight,he,zero_dotProduct,zero_smul]

theorem residue_trio (hp : d.pivot i z 0) (ht : h.Trio i j k l) (w : V F₃) (m n : Axis) :
    d.residue z w m n = d.part z w m n (h.group j) + d.part z w m n (h.group k) +
      d.part z w m n (h.group l) := by
  have he := ht.diff
  rw [d.residue_light,h.trio_cover ht,
    d.part_union _ _ _ _ (Set.disjoint_union_right.mpr ⟨h.group_disjoint he.ba,
      Set.disjoint_union_right.mpr ⟨h.group_disjoint he.ca,h.group_disjoint he.da⟩⟩),
    d.part_union _ _ _ _ (Set.disjoint_union_right.mpr
      ⟨h.group_disjoint he.cb,h.group_disjoint he.db⟩),
    d.part_union _ _ _ _ (h.group_disjoint he.dc),d.part_base hp le_rfl,zero_add,add_assoc]

theorem uneven_rank (hp : d.pivot i z 0) (ht : h.Uneven i j k l) (hw : h.weight w j = 0) :
    ∃ X ∈ h.B (h.group k), ∃ a : Axis → V F₃,
      ∀ m n, d.residue z w m n = dy (d.project z m X) (a n) := by
  obtain ⟨X,hx⟩ := h.column_of (h.trio_left ht.trio) ht.pair.le
  obtain ⟨a,ha⟩ := d.part_reg hp ht.trio.second hx
  refine ⟨_,hx.mem,fun n => h.weight w k • a n,?_⟩
  intro m n
  rw [d.residue_trio hp ht.trio,d.part_zero ht.trio.first hw,
    d.part_base hp (h.uneven_one ht),zero_add,add_zero,ha,dy,dy,vecMulVec_smul]

structure Expansion (i j k l : I) (z : V F₃) (X Y Z : M F₃)
    (a b c : Axis → V F₃) : Prop where
  pivot : d.pivot i z 0
  even : h.Even i j k l
  first : h.Column i j X
  second : h.Column i k Y
  third : h.Column i l Z
  eq : ∀ w m n, d.residue z w m n =
    h.weight w j • dy (d.project z m X) (a n) +
    h.weight w k • dy (d.project z m Y) (b n) +
    h.weight w l • dy (d.project z m Z) (c n)

theorem expansion (hp : d.pivot i z 0) (ht : h.Even i j k l) :
    ∃ X Y Z a b c, d.Expansion i j k l z X Y Z a b c := by
  obtain ⟨X,hx⟩ := h.column_of ht.trio ht.a.le
  obtain ⟨Y,hy⟩ := h.column_of (h.even_left ht).trio ht.b.le
  obtain ⟨Z,hz⟩ := h.column_of (h.even_left (h.even_right ht)).trio ht.c.le
  obtain ⟨a,ha⟩ := d.part_reg hp ht.trio.first hx
  obtain ⟨b,hb⟩ := d.part_reg hp ht.trio.second hy
  obtain ⟨c,hc⟩ := d.part_reg hp ht.trio.third hz
  refine ⟨X,Y,Z,a,b,c,hp,ht,hx,hy,hz,?_⟩
  intro w m n
  rw [d.residue_trio hp ht.trio,ha,hb,hc]

theorem expansion_left {a b c : Axis → V F₃} (he : d.Expansion i j k l z X Y Z a b c) :
    d.Expansion i k j l z Y X Z b a c := by
  refine ⟨he.pivot,h.even_left he.even,he.second,he.first,he.third,?_⟩
  intro w m n
  rw [he.eq,add_comm (_ • _) (_ • _)]

theorem expansion_right {a b c : Axis → V F₃} (he : d.Expansion i j k l z X Y Z a b c) :
    d.Expansion i j l k z X Z Y a c b := by
  refine ⟨he.pivot,h.even_right he.even,he.first,he.third,he.second,?_⟩
  intro w m n
  rw [he.eq]
  abel

theorem left_top (z w : V F₃) :
    d.residue z w 1 0 = d.S w - d.values w 0 • d.S z := by
  rw [residue,d.diag,Matrix.mul_smul,mul_one]

theorem left_bottom (z w : V F₃) :
    d.residue z w 1 1 = d.values w 1 • 1 - d.S z * d.P w := by
  rw [residue,d.diag]

theorem right_top (z w : V F₃) :
    d.residue z w 2 0 = d.H w - d.values w 0 • d.H z := by
  rw [residue,d.diag,Matrix.mul_smul,mul_one]

theorem right_bottom (z w : V F₃) :
    d.residue z w 2 1 = -(d.values w 2 • 1) - d.H w - d.H z * d.P w := by
  rw [residue,d.third_row]

theorem right_sum (z w : V F₃) :
    d.residue z w 2 0 + d.residue z w 2 1 =
      -(d.values w 2 • 1 + d.H z * (d.values w 0 • 1 + d.P w)) := by
  rw [d.right_top,d.right_bottom,mul_add,Matrix.mul_smul,mul_one]
  abel

theorem project_light (hp : d.pivot i z 0) (hj : j ∈ h.other i)
    (hu : d.r m ∈ h.window j) (hx : X ∈ h.B (h.other j)) :
    h.x j ⬝ᵥ d.project z m X = 0 := by
  have he := h.window_against hp hj hu
  have ht := h.window_all hu hx
  rw [dotProduct_mulVec,dotProduct_comm] at ht
  rw [project,dotProduct_sub,dotProduct_mulVec,he,zero_dotProduct,ht,sub_self]

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem regular_silent (hj : h.Regular j) (hu : u ∈ h.window j) (hw : h.weight w j = 0) :
    h.actor w (dy (h.x j) u) = 0 := by
  rw [h.actor_sum]
  refine sum_eq_zero fun k hk => ?_
  by_cases hn : k ∈ h.group j
  · rw [h.regular_zero hj hw hn,zero_mul,zero_smul]
  rw [h.window_kill hu ⟨Set.mem_toFinset.mp hk,hn⟩,mul_zero,zero_smul]

theorem regular_tile (hj : h.Regular j) (hu : u ∈ h.window j) (hw : h.weight w j = 0)
    (v : V F₃) : h.x j ᵥ* h.tile w u v = 0 := by
  rw [h.tile_row,h.regular_silent hj hu hw,zero_mulVec]

theorem regular_probe (hj : h.Regular j) (hu : u ∈ h.window j) (hw : h.weight w j = 0)
    (hp : h.probe u v) : h.reading u v w = 0 := by
  have he := h.regular_tile hj hu hw v
  rw [h.tile_diag hp,vecMul_smul,vecMul_one] at he
  exact (smul_eq_zero.mp he).resolve_right (h.x_ne hj.live.1)

theorem weight_sub (j : I) (v w : V F₃) (a : F₃) :
    h.weight (w - a • v) j = h.weight w j - a * h.weight v j := by
  simp only [weight,dotProduct_sub,dotProduct_smul,smul_eq_mul]

theorem regular_scale (hj : h.Regular j) (hu : u ∈ h.window j) (hw : h.weight w j ≠ 0)
    (z v : V F₃) : h.x j ᵥ* h.tile z u v =
      (h.weight z j / h.weight w j) • (h.x j ᵥ* h.tile w u v) := by
  have ht : h.weight (z - (h.weight z j / h.weight w j) • w) j = 0 := by
    rw [h.weight_sub,div_mul_cancel₀ _ hw,sub_self]
  have he := h.regular_tile hj hu ht v
  have hp : h.tile (z - (h.weight z j / h.weight w j) • w) u v =
      h.tile z u v - (h.weight z j / h.weight w j) • h.tile w u v := by
    rw [sub_eq_add_neg,←neg_smul,h.tile_zadd,h.tile_zmul,neg_smul,sub_eq_add_neg]
  rwa [hp,vecMul_sub,vecMul_smul,sub_eq_zero] at he

end Board

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem regular_axis (hj : h.Regular j) (hu : d.r m ∈ h.window j) (hw : h.weight w j = 0) :
    d.values w m = 0 := h.regular_probe hj hu hw (d.probe m)

theorem regular_axis_ne (hj : h.Regular j) (hu : d.r m ∈ h.window j) :
    h.weight (d.coord m) j ≠ 0 := by
  intro hn
  exact one_ne_zero ((d.val_same m).symm.trans (d.regular_axis hj hu hn))

theorem regular_axis_zero (hj : h.Regular j) (hu : d.r m ∈ h.window j) (hv : d.values w m = 0) :
    h.weight w j = 0 := by
  have hn := d.regular_axis_ne hj hu
  have he := h.regular_scale hj hu hn w (d.q m)
  change h.x j ᵥ* d.M₀ w m m = _ • (h.x j ᵥ* d.M₀ (d.coord m) m m) at he
  rw [d.row_diag,d.row_diag,hv,d.val_same,zero_smul,one_smul] at he
  exact (div_eq_zero_iff.mp ((smul_eq_zero.mp he.symm).resolve_right
    (h.x_ne hj.live.1))).resolve_right hn

theorem regular_two (hj : h.Regular j) (hu : d.r m ∈ h.window j) (hv : d.r n ∈ h.window j) :
    m = n := by
  by_contra hn
  exact d.regular_axis_ne hj hu (d.regular_axis_zero hj hv (d.val_off hn))

theorem slot_fixed (hs : d.Slot i j y) (hj : h.Regular j) :
    (y ⬝ᵥ d.r 1 = 0 ∧ y ⬝ᵥ d.r 2 ≠ 0) ∨ (y ⬝ᵥ d.r 1 ≠ 0 ∧ y ⬝ᵥ d.r 2 = 0) := by
  have he : ¬ (y ⬝ᵥ d.r 1 = 0 ∧ y ⬝ᵥ d.r 2 = 0) := fun hh =>
    (by decide : (1 : Axis) ≠ 2) (d.regular_two hj ((h.on_screen hs.screen).mpr hh.1)
      ((h.on_screen hs.screen).mpr hh.2))
  rcases d.slot_one hs with hv|hv
  · exact Or.inl ⟨hv,fun hh => he ⟨hv,hh⟩⟩
  exact Or.inr ⟨fun hh => he ⟨hh,hv⟩,hv⟩

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem add_rank (X Y : M F₃) : (X + Y).rank ≤ X.rank + Y.rank := by
  have he : rPart (X + Y) ≤ rPart X ⊔ rPart Y := by
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_add]
    exact Submodule.mem_sup.mpr ⟨_,in_rows X x,_,in_rows Y x,rfl⟩
  rw [←rPart_dim,←rPart_dim X,←rPart_dim Y]
  refine (finrank_mono he).trans ?_
  rw [←finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem neg_rank (X : M F₃) : (-X).rank = X.rank := by
  have he : rPart (-X) = rPart X := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rw [vecMulLinear_apply,vecMul_neg]
      exact neg_mem (in_rows _ _)
    rintro ⟨y,rfl⟩
    refine ⟨-y,?_⟩
    rw [vecMulLinear_apply,vecMulLinear_apply,neg_vecMul,vecMul_neg,neg_neg]
  rw [←rPart_dim,he,rPart_dim]

theorem scalar_rank (ha : α ≠ 0) : (α • (1 : M F₃)).rank = 3 := by
  have he : rPart (α • (1 : M F₃)) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact ⟨α⁻¹ • x,by rw [vecMulLinear_apply,vecMul_smul,vecMul_one,smul_inv_smul₀ ha]⟩
  rw [←rPart_dim,he,finrank_top,dimV]

theorem near_scalar (ha : α ≠ 0) (hh : (α • 1 + B * X).rank ≤ 1) : 2 ≤ B.rank := by
  have he := add_rank (α • 1 + B * X) (-(B * X))
  rw [add_neg_cancel_right,scalar_rank ha,neg_rank] at he
  have := Matrix.rank_mul_le_left B X
  omega

theorem origin (X : M F₃) : 3 ≤ X.rank + (1 + X).rank := by
  have he := add_rank (-X) (1 + X)
  rw [add_comm 1,neg_add_cancel_left,Matrix.rank_one,neg_rank,add_comm X 1] at he
  exact he

end Row

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Full (i : I) : Prop where
  solo : d.Solo i
  rankA : d.A₀.rank = 1
  rankB : d.B₀.rank = 2
  shift : (1 + d.C₀).rank = 1

theorem full_of (hi : d.Solo i) (hb : 2 ≤ d.B₀.rank) : d.Full i := by
  have ha := Row.row_rank (d.solo_A hi)
  rw [rPart_dim] at ha
  have ht := rank_total (d.solo_AC hi)
  have he := rank_total (d.solo_BC hi)
  have hh := Row.origin d.C₀
  exact ⟨hi,by omega,by omega,by omega⟩

theorem shift_B (hi : d.Solo i) (hc : 2 ≤ d.A₀.rank) : d.swap12.Full i := by
  apply d.swap12.full_of (d.solo_swap hi)
  rw [B₀,d.swap12_coord0]
  exact hc

theorem uneven_rank_B (hp : d.pivot i z 0) (ht : h.Uneven i j k l) (hw : h.weight w j = 0)
    (hn : d.values w 2 ≠ 0) : 2 ≤ (d.H z).rank := by
  obtain ⟨X,_,a,ha⟩ := d.uneven_rank hp ht hw
  have he := d.right_sum z w
  rw [ha,ha,dy,dy,←vecMulVec_add] at he
  apply Row.near_scalar (X := d.values w 0 • 1 + d.P w) hn
  rw [←Row.neg_rank,←he]
  exact Matrix.rank_vecMulVec_le _ _

theorem uneven_full (hi : d.Solo i) (ht : h.Uneven i j k l)
    (hu : d.r 1 ∈ h.window j) : d.Full i := by
  have he := d.regular_axis_zero ht.trio.first hu
    (d.val_off (show (2 : Axis) ≠ 1 by decide))
  exact d.full_of hi (d.uneven_rank_B (d.solo_pivot hi) ht he (by rw [d.val_same];decide))

theorem uneven_or_swap (hi : d.Solo i) (ht : h.Uneven i j k l) :
    d.Full i ∧ d.r 1 ∈ h.window j ∨ d.swap12.Full i ∧ d.r 2 ∈ h.window j := by
  obtain ⟨y,hy⟩ := d.slot hi (h.uneven_heavy ht) ht.trio.diff.ba
  rcases d.slot_one hy with he|he
  · have hh := (h.on_screen hy.screen).mpr he
    exact Or.inl ⟨d.uneven_full hi ht hh,hh⟩
  have hh := (h.on_screen hy.screen).mpr he
  exact Or.inr ⟨d.swap12.uneven_full (d.solo_swap hi) ht hh,hh⟩

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem decompose (ha : A.rank = 1) :
    ∃ r u, r ≠ 0 ∧ u ≠ 0 ∧ rPart A = F₃ ∙ r ∧ A = dy u r := by
  have he : finrank F₃ (rPart A) = 1 := (rPart_dim A).trans ha
  obtain ⟨r,hr,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show rPart A ≠ ⊥ by
    intro ht
    rw [ht,finrank_bot] at he
    omega)
  have ht := line_of_mem hr hn he.le
  obtain ⟨u,hu⟩ := mem_rows_ray.mp (rPart_le.mp ht.le)
  refine ⟨r,u,hn,?_,ht,hu⟩
  intro hh
  rw [hu,hh,dy,zero_vecMulVec,Matrix.rank_zero] at ha
  omega

theorem scalar_dy (ha : A = dy u r) (h₀ : A ≠ 0) (hh : A * A * A = A) :
    r ⬝ᵥ u ≠ 0 := by
  intro hn
  have ht : A * A = 0 := by
    rw [ha,dy,vecMulVec_mul_vecMulVec,hn,zero_smul,vecMulVec_zero]
  rw [ht,zero_mul] at hh
  exact h₀ hh.symm

theorem together (ha : A.rank = 1) (hc : (1 + C).rank = 1) (he : A * C = 0)
    (hb : B * (1 + C) = 0) (hh : A * A * A = A) :
    ∃ r u v, A = dy u r ∧ 1 + C = dy v r ∧ r ⬝ᵥ u ≠ 0 ∧ r ⬝ᵥ v = 1 ∧ B *ᵥ v = 0 := by
  obtain ⟨r,u,hr,hu,hq,ha'⟩ := decompose ha
  have hl := rows_zero he
  rw [hq] at hl
  have ht := eq_of_le_of_finrank_le (hl.trans (zero_plus C))
    (by rw [rPart_dim,hc,finrank_span_singleton hr])
  obtain ⟨v,hv⟩ := mem_rows_ray.mp (rPart_le.mp ht.ge)
  have hs : r ᵥ* C = 0 := zero.mp (hl (mem_span_singleton_self _))
  have hd := congrArg (r ᵥ* ·) hv
  rw [vecMul_add,vecMul_one,hs,add_zero,dy,vecMul_vecMulVec] at hd
  refine ⟨r,u,v,ha',hv,scalar_dy ha' (by rw [ha'];exact dy_ne hu hr) hh,?_,?_⟩
  · exact smul_left_injective F₃ hr (hd.symm.trans (one_smul _ _).symm)
  by_contra hn
  rw [hv,dy,mul_vecMulVec] at hb
  exact dy_ne hn hr hb

theorem right_null (hr : B.rank = 2) : finrank F₃ B.mulVecLin.ker = 1 := by
  have ht := B.mulVecLin.finrank_range_add_finrank_ker
  have hv : finrank F₃ B.mulVecLin.range = 2 := (cPart_dim B).trans hr
  rw [hv,dimV] at ht
  exact Nat.add_left_cancel (n := 2) (k := 1) ht

theorem complement (hr : B.rank = 2) (hb : B * B * B = B) (hv : B *ᵥ v = 0)
    (ht : r ⬝ᵥ v = 1) :
    ∃ g, g ⬝ᵥ v = 1 ∧ g ᵥ* B = 0 ∧ 1 - B * B = dy v g := by
  let g := r ᵥ* (1 - B * B)
  have he : (1 - B * B) *ᵥ v = v := by
    rw [sub_mulVec,one_mulVec,←mulVec_mulVec,hv,mulVec_zero,sub_zero]
  have hn : v ≠ 0 := by
    intro hh
    rw [hh,dotProduct_zero] at ht
    exact zero_ne_one ht
  refine ⟨g,by rw [show g = _ from rfl,←dotProduct_mulVec,he,ht],?_,?_⟩
  · unfold g
    rw [vecMul_vecMul,sub_mul,one_mul,hb,sub_self,vecMul_zero]
  apply Matrix.mulVec_injective
  funext x
  have hl := line_of_mem (show v ∈ B.mulVecLin.ker from hv) hn (right_null hr).le
  have hx : (1 - B * B) *ᵥ x ∈ B.mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,mul_sub,mul_one,←mul_assoc,
      hb,sub_self,zero_mulVec]
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (hl.le hx)
  change (1 - B * B) *ᵥ x = dy v g *ᵥ x
  unfold g
  rw [dy_project,←dotProduct_mulVec,←ha,dotProduct_smul,ht,smul_eq_mul,mul_one]

end Row

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

def scale (a : V F₃) (ha : ∀ m, a m ≠ 0) : Frame h where
  p m := (a m)⁻¹ • d.p m
  r m := a m • d.r m
  t m := a m • d.t m
  q := d.q
  shape := by
    have he : ∀ m, dy ((a m)⁻¹ • d.p m) (a m • d.t m) = dy (d.p m) (d.t m) := by
      intro m
      rw [dy,dy,smul_vecMulVec,vecMulVec_smul,inv_smul_smul₀ (ha m)]
    refine ⟨?_,fun m => smul_mem _ _ (d.shape.short m),?_,?_,d.shape.total,?_,?_⟩
    · intro m n
      rw [smul_dotProduct,dotProduct_smul,d.shape.dual]
      by_cases hn : m = n
      · rw [hn,smul_inv_smul₀ (ha n)]
      rw [ite_eq_right hn,smul_zero,smul_zero]
    · intro m
      rw [smul_dotProduct,d.shape.kill m,smul_zero]
    · intro m n hn
      rw [smul_dotProduct]
      exact smul_ne_zero (ha _) (d.shape.hit _ _ hn)
    · intro m
      rw [he]
      exact d.atomic _
    intro k hk
    obtain ⟨m,hm⟩ := d.shape.cover _ hk
    exact ⟨m,by rw [he];exact hm⟩

theorem scale_values (a : V F₃) (ha : ∀ m, a m ≠ 0) (z : V F₃) (m : Axis) :
    (d.scale a ha).values z m = a m * d.values z m := by
  change (a m • d.r m) ⬝ᵥ h.sectionMap z *ᵥ d.q m = _
  rw [smul_dotProduct,smul_eq_mul]
  rfl

theorem scale_coord (a : V F₃) (ha : ∀ m, a m ≠ 0) (hm : a m = 1) :
    (d.scale a ha).coord m = d.coord m := by
  apply (d.scale a ha).values_injective
  funext n
  rw [values_coord,d.scale_values,d.values_coord,Pi.single_apply]
  by_cases hn : n = m
  · rw [hn,hm,one_mul]
  rw [ite_eq_right hn,mul_zero]

theorem scale_M₀ (a : V F₃) (ha : ∀ m, a m ≠ 0) (z : V F₃) (m n : Axis) :
    (d.scale a ha).M₀ z m n = a m • d.M₀ z m n :=
  h.tile_smul _ _ _ _

structure Normal (i : I) (r v u g : V F₃) : Prop where
  solo : d.Solo i
  A : d.A₀ = dy u r
  C : 1 + d.C₀ = dy v r
  ru : r ⬝ᵥ u = 1
  rv : r ⬝ᵥ v = 1
  gv : g ⬝ᵥ v = 1
  Bv : d.B₀ *ᵥ v = 0
  gB : g ᵥ* d.B₀ = 0
  B₂ : 1 - d.B₀ * d.B₀ = dy v g

theorem standard (hf : d.Full i) : ∃ (e : Frame h) (r v u g : V F₃), e.Normal i r v u g ∧
    ∀ x, d.r 1 ∈ h.window x → e.r 1 ∈ h.window x := by
  obtain ⟨r,u,v,ha,hc,hu,hv,hb⟩ := Row.together hf.rankA hf.shift
    (d.solo_AC hf.solo) (d.solo_BC hf.solo) d.A_cube
  obtain ⟨g,hg,hg',hh⟩ := Row.complement hf.rankB d.B_cube hb hv
  let a : V F₃ := ![1,(r ⬝ᵥ u)⁻¹,1]
  have hn : ∀ m, a m ≠ 0 := by
    intro m
    fin_cases m
    · exact one_ne_zero
    · exact inv_ne_zero hu
    exact one_ne_zero
  let e := d.scale a hn
  have he : e.coord 0 = d.coord 0 := d.scale_coord _ _ rfl
  have h₀ : e.B₀ = d.B₀ := by
    unfold B₀ H
    rw [he,d.scale_M₀,show a 2 = 1 from rfl,one_smul]
  refine ⟨e,r,v,(r ⬝ᵥ u)⁻¹ • u,g,⟨?_,?_,?_,?_,hv,hg,?_,?_,?_⟩,?_⟩
  · rw [Solo,he]
    exact hf.solo
  · unfold A₀ S
    rw [he,d.scale_M₀,show d.M₀ (d.coord 0) 1 0 = _ from ha,dy,dy,smul_vecMulVec]
    rfl
  · unfold C₀ P
    rw [he,d.scale_M₀,show a 0 = 1 from rfl,one_smul]
    exact hc
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  · rwa [h₀]
  · rwa [h₀]
  · rwa [h₀]
  exact fun _ hx => smul_mem _ (a 1) hx

namespace Normal

variable {d : Frame h} (p : d.Normal i r v u g)
include p

theorem u_ne : u ≠ 0 := by
  intro hn
  have he := p.ru
  rw [hn,dotProduct_zero] at he
  exact zero_ne_one he

theorem v_ne : v ≠ 0 := by
  intro hn
  have he := p.rv
  rw [hn,dotProduct_zero] at he
  exact zero_ne_one he

theorem r_ne : r ≠ 0 := by
  intro hn
  have he := p.rv
  rw [hn,zero_dotProduct] at he
  exact zero_ne_one he

theorem g_ne : g ≠ 0 := by
  intro hn
  have he := p.gv
  rw [hn,zero_dotProduct] at he
  exact zero_ne_one he

theorem row_C (x : V F₃) : x ᵥ* d.C₀ = (x ⬝ᵥ v) • r - x := by
  have he := congrArg (x ᵥ* ·) p.C
  rw [vecMul_add,vecMul_one,dy,vecMul_vecMulVec] at he
  exact eq_sub_of_add_eq' he

theorem col_C (x : V F₃) : d.C₀ *ᵥ x = (r ⬝ᵥ x) • v - x := by
  have he := congrArg (· *ᵥ x) p.C
  rw [add_mulVec,one_mulVec,dy_project] at he
  exact eq_sub_of_add_eq' he

theorem row_A (x : V F₃) : x ᵥ* d.A₀ = (x ⬝ᵥ u) • r := by
  rw [p.A,dy,vecMul_vecMulVec]

theorem row_BB (x : V F₃) : x ᵥ* d.B₀ ᵥ* d.B₀ = x - (x ⬝ᵥ v) • g := by
  have he := congrArg (x ᵥ* ·) p.B₂
  rw [vecMul_sub,vecMul_one,dy,vecMul_vecMulVec] at he
  rw [vecMul_vecMul,←he,sub_sub_cancel]

theorem col_BB (x : V F₃) : d.B₀ *ᵥ d.B₀ *ᵥ x = x - (g ⬝ᵥ x) • v := by
  have he := congrArg (· *ᵥ x) p.B₂
  rw [sub_mulVec,one_mulVec,dy_project] at he
  rw [mulVec_mulVec,←he,sub_sub_cancel]

omit p in
theorem P_comm (w : V F₃) : d.P w * d.C₀ = d.C₀ * d.P w := d.pair_P_comm w (d.coord 0)

omit p in
theorem S_comm (w : V F₃) : d.S w * d.A₀ = d.A₀ * d.S w := d.commute _ _ _ _ _

omit p in
theorem H_comm (w : V F₃) : d.H w * d.B₀ = d.B₀ * d.H w := d.commute _ _ _ _ _

omit [Fintype I] p in
theorem diagonal {x y : V F₃} (hr : x ⬝ᵥ y = 1) (he : X * dy y x = dy y x * X) :
    X *ᵥ y = (x ⬝ᵥ X *ᵥ y) • y ∧ x ᵥ* X = (x ⬝ᵥ X *ᵥ y) • x := by
  constructor
  · have hh := congrArg (· *ᵥ y) he
    rw [←mulVec_mulVec,←mulVec_mulVec,dy_project,hr,one_smul,dy_project] at hh
    exact hh
  have hh := congrArg (x ᵥ* ·) he
  rw [←vecMul_vecMul,←vecMul_vecMul,dy,vecMul_vecMulVec,vecMul_vecMulVec,
    hr,one_smul,←dotProduct_mulVec] at hh
  exact hh.symm

theorem P_eigen (w : V F₃) :
    d.P w *ᵥ v = (r ⬝ᵥ d.P w *ᵥ v) • v ∧ r ᵥ* d.P w = (r ⬝ᵥ d.P w *ᵥ v) • r := by
  apply diagonal p.rv
  rw [←p.C,mul_add,add_mul,mul_one,one_mul,P_comm w]

theorem S_eigen (w : V F₃) :
    d.S w *ᵥ u = (r ⬝ᵥ d.S w *ᵥ u) • u ∧ r ᵥ* d.S w = (r ⬝ᵥ d.S w *ᵥ u) • r := by
  apply diagonal p.ru
  rw [←p.A,S_comm w]

theorem H_eigen (w : V F₃) :
    d.H w *ᵥ v = (g ⬝ᵥ d.H w *ᵥ v) • v ∧ g ᵥ* d.H w = (g ⬝ᵥ d.H w *ᵥ v) • g := by
  apply diagonal p.gv
  rw [←p.B₂,mul_sub,sub_mul,mul_one,one_mul,←mul_assoc,H_comm w,mul_assoc,
    H_comm w,mul_assoc]

theorem response (ht : x ᵥ* h.tile (d.coord 0) (d.linear t) (d.q 0) = 0) :
    t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.B₀) = 0 := by
  rw [d.tile_linear,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul] at ht
  change t 0 • (x ᵥ* d.M₀ (d.coord 0) 0 0) +
    t 1 • (x ᵥ* d.A₀) + t 2 • (x ᵥ* d.B₀) = 0 at ht
  rwa [d.row_diag,d.val_same,one_smul,p.row_A,smul_smul] at ht

theorem scalar (ht : t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.B₀) = 0) :
    t 0 * (x ⬝ᵥ v) + t 1 * (x ⬝ᵥ u) = 0 := by
  have he := congrArg (· ⬝ᵥ v) ht
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    p.rv,←dotProduct_mulVec,p.Bv,dotProduct_zero,smul_zero,add_zero,zero_dotProduct,
    smul_eq_mul,smul_eq_mul,mul_one] at he
  exact he

theorem dark_response (hj : j ∈ h.dark) :
    d.coeffs j 0 • h.x j + (d.coeffs j 1 * (h.x j ⬝ᵥ u)) • r +
      d.coeffs j 2 • (h.x j ᵥ* d.B₀) = 0 :=
  p.response (d.dark_zero hj _ _)

theorem dark_scalar (hj : j ∈ h.dark) :
    d.coeffs j 0 * (h.x j ⬝ᵥ v) + d.coeffs j 1 * (h.x j ⬝ᵥ u) = 0 :=
  p.scalar (p.dark_response hj)

theorem dark_v (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0) : d.coeffs j 1 ≠ 0 := by
  intro hh
  have ht := p.dark_scalar hj
  rw [hh,zero_mul,add_zero] at ht
  exact d.coeff_not_pair hj ((mul_eq_zero.mp ht).resolve_right hn) hh

theorem col_uv (y : V F₃) : (y ᵥ* d.C₀) ⬝ᵥ v = 0 := by
  rw [←dotProduct_mulVec,p.col_C,p.rv,one_smul,sub_self,dotProduct_zero]

end Normal

structure Ordered (i j k l : I) (r v u g : V F₃) : Prop extends d.Normal i r v u g where
  group : h.Uneven i j k l
  axis : d.r 1 ∈ h.window j

theorem ordered (hi : d.Solo i) (ht : h.Uneven i j k l) :
    ∃ (e : Frame h) (r v u g : V F₃), e.Ordered i j k l r v u g := by
  rcases d.uneven_or_swap hi ht with ⟨hf,hu⟩|⟨hf,hu⟩
  · obtain ⟨e,r,v,u,g,h₀,h₁⟩ := d.standard hf
    exact ⟨e,r,v,u,g,h₀,ht,h₁ j hu⟩
  obtain ⟨e,r,v,u,g,h₀,h₁⟩ := d.swap12.standard hf
  exact ⟨e,r,v,u,g,h₀,ht,h₁ j hu⟩

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem at_i : i ∈ h.light := p.group.trio.diff.a
theorem at_j : j ∈ h.light := p.group.trio.diff.b
theorem at_k : k ∈ h.light := p.group.trio.diff.c
theorem off : j ∉ h.group i := p.group.trio.diff.ba
theorem other : j ∈ h.other i := ⟨p.at_j.1,p.off⟩
theorem pivot : d.pivot i (d.coord 0) 0 := d.solo_pivot p.solo
theorem triple : h.Heavy j := h.uneven_heavy p.group

theorem miss : h.weight (d.coord 2) j = 0 :=
  d.regular_axis_zero p.group.trio.first p.axis (d.val_off (by decide))

theorem slot : ∃ y, d.Slot i j y ∧ y ⬝ᵥ d.r 1 = 0 ∧ y ⬝ᵥ d.r 2 ≠ 0 := by
  obtain ⟨y,hy⟩ := d.slot p.solo p.triple p.off
  exact ⟨y,hy,(d.slot_fixed hy p.group.trio.first).resolve_right
    (fun ht => ht.1 ((h.on_screen hy.screen).mp p.axis))⟩

theorem ju : h.x j ⬝ᵥ u = 0 := by
  obtain ⟨y,hy,h₀,_⟩ := p.slot
  have he := d.slot_A hy
  rw [h₀,zero_smul,p.row_A] at he
  exact (smul_eq_zero.mp he).resolve_right p.r_ne

theorem jv : h.x j ⬝ᵥ v = 0 := by
  obtain ⟨y,hy,_,h₁⟩ := p.slot
  have he := Row.neg.mp (d.slot_neg hy h₁)
  have ht := p.col_uv (h.x j)
  rw [he,neg_dotProduct,neg_eq_zero] at ht
  exact ht

end Ordered

structure Generator (k : I) (v s : V F₃) : Prop where
  col : ∃ X ∈ h.B (h.group k), d.project (d.coord 0) 1 X = s ∧ d.project (d.coord 0) 2 X = v
  top : ∃ a : V F₃, d.S (d.coord 2) = dy s a ∧ d.H₂ = dy v a
  sum : ∃ b : V F₃, 1 + d.B₀ * d.P (d.coord 2) = dy v b

theorem project_smul (z : V F₃) (m : Axis) (X : M F₃) (a : F₃) :
    d.project z m (a • X) = a • d.project z m X := by
  rw [project,project,vecMul_smul,vecMul_smul,mulVec_smul,smul_sub]

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem at_two :
    ∃ X ∈ h.B (h.group k), ∃ a b : V F₃,
      d.S (d.coord 2) = dy (d.project (d.coord 0) 1 X) a ∧
      d.H₂ = dy (d.project (d.coord 0) 2 X) a ∧
      1 + d.B₀ * d.P (d.coord 2) = dy (d.project (d.coord 0) 2 X) b := by
  obtain ⟨X,hx,a,ha⟩ := d.uneven_rank p.pivot p.group p.miss
  have hn := d.val_off (show (2 : Axis) ≠ 0 by decide)
  refine ⟨X,hx,a 0,-(a 0 + a 1),?_,?_,?_⟩
  · have he := ha 1 0
    rwa [d.left_top,hn,zero_smul,sub_zero] at he
  · have he := ha 2 0
    rwa [d.right_top,hn,zero_smul,sub_zero] at he
  have he := d.right_sum (d.coord 0) (d.coord 2)
  rw [ha,ha,d.val_same,one_smul,hn,zero_smul,zero_add] at he
  rw [dy,vecMulVec_neg,vecMulVec_add]
  apply neg_injective
  rw [neg_neg]
  exact he.symm

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem right_v : (1 + d.B₀ * d.P (d.coord 2)) *ᵥ v = v := by
  rw [add_mulVec,one_mulVec,←mulVec_mulVec,(p.P_eigen _).1,mulVec_smul,p.Bv,
    smul_zero,add_zero]

theorem generator : ∃ s, d.Generator k v s := by
  obtain ⟨X,hx,a,b,h₁,h₂,h₃⟩ := p.at_two
  have he := p.right_v
  rw [h₃,dy_project] at he
  have hn : b ⬝ᵥ v ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at he
    exact p.v_ne he.symm
  let c := b ⬝ᵥ v
  let s := c • d.project (d.coord 0) 1 X
  refine ⟨s,⟨c • X,smul_mem _ _ hx,d.project_smul _ _ _ _,?_⟩,⟨c⁻¹ • a,?_,?_⟩,
    c⁻¹ • b,?_⟩
  · rw [d.project_smul]
    exact he
  · unfold s c
    rw [dy,smul_vecMulVec,vecMulVec_smul,smul_inv_smul₀ hn]
    exact h₁
  · rw [←he]
    unfold c
    rw [dy,smul_vecMulVec,vecMulVec_smul,smul_inv_smul₀ hn]
    exact h₂
  rw [←he]
  unfold c
  rw [dy,smul_vecMulVec,vecMulVec_smul,smul_inv_smul₀ hn]
  exact h₃

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem dark_project (hi : i ∈ h.dark) (hx : X ∈ h.B h.light)
    (hz : d.values z 0 = 1) :
    d.coeffs i 1 * (h.x i ⬝ᵥ d.project z 1 X) +
    d.coeffs i 2 * (h.x i ⬝ᵥ d.project z 2 X) = 0 := by
  have ha : h.annihilates (h.x i) (h.leg i) :=
    fun j hj => h.dark_confined hi j hj.1 (fun e => hj.2 (e.symm ▸ hi.2))
  have hg := h.light_kill ha hx
  rw [←d.leg_linear,d.linear_full,add_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_mulVec _ X,dotProduct_mulVec _ X,
    dotProduct_mulVec _ X,dotProduct_comm _ (h.x i),dotProduct_comm _ (h.x i),
    dotProduct_comm _ (h.x i),smul_eq_mul,smul_eq_mul,smul_eq_mul] at hg
  have he := d.dark_zero hi z (d.q 0)
  rw [d.tile_linear,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul] at he
  change d.coeffs i 0 • (h.x i ᵥ* d.M₀ z 0 0) +
    d.coeffs i 1 • (h.x i ᵥ* d.M₀ z 1 0) + d.coeffs i 2 • (h.x i ᵥ* d.M₀ z 2 0) = 0 at he
  rw [d.row_diag,hz,one_smul] at he
  have ht := congrArg (· ⬝ᵥ d.r 0 ᵥ* X) he
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,zero_dotProduct] at ht
  rw [project,project,dotProduct_sub,dotProduct_sub,
    dotProduct_mulVec (h.x i) (d.M₀ z 1 0),dotProduct_mulVec (h.x i) (d.M₀ z 2 0)]
  linear_combination hg - ht

theorem dark_column (hi : i ∈ h.dark) (hj : j ∈ h.light)
    (hx : X ∈ h.B (h.group j)) (hz : d.values z 0 = 1) :
    d.coeffs i 1 * (h.x i ⬝ᵥ d.project z 1 X) +
    d.coeffs i 2 * (h.x i ⬝ᵥ d.project z 2 X) = 0 := by
  obtain ⟨q,hq⟩ := h.has_plane
  exact d.dark_project hi (hull_mono _ (h.light_group hq hj) hx) hz

theorem full_range (hh : ∀ i ∈ h.dark, d.coeffs i ∈ cPart X) (hz : X *ᵥ x = 0) : x = 0 := by
  have he : Function.Injective X.vecMulLinear := by
    intro a b hab
    apply sub_eq_zero.mp
    apply d.coeff_total
    intro i hi
    obtain ⟨y,hy⟩ := hh i hi
    rw [←hy,mulVecLin_apply,dotProduct_comm,dotProduct_mulVec,sub_vecMul,
      ←vecMulLinear_apply,←vecMulLinear_apply,hab,sub_self,zero_dotProduct]
  have hs := LinearMap.injective_iff_surjective.mp he
  ext m
  obtain ⟨y,hy⟩ := hs (Pi.single m 1)
  have ht := congrArg (· ⬝ᵥ x) hy
  rw [vecMulLinear_apply,←dotProduct_mulVec,hz,dotProduct_zero,
    dotProduct_comm (Pi.single m 1),dotProduct_single,mul_one] at ht
  exact ht.symm

theorem member_col (hn : α ≠ 0) (hh : α • x = X *ᵥ y) : x ∈ cPart X := by
  refine ⟨α⁻¹ • y,?_⟩
  rw [mulVecLin_apply,mulVec_smul,←hh,inv_smul_smul₀ hn]

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem js (hh : d.Generator k v s) : h.x j ⬝ᵥ s = 0 := by
  obtain ⟨X,hx,h₀,_⟩ := hh.col
  rw [←h₀]
  exact d.project_light p.pivot p.other p.axis (hull_mono _ (h.group_other p.group.trio.diff.cb) hx)

theorem dark_second (hh : d.Generator k v s) (hi : o₀ ∈ h.dark) :
    d.coeffs o₀ 1 * (h.x o₀ ⬝ᵥ s) + d.coeffs o₀ 2 * (h.x o₀ ⬝ᵥ v) = 0 := by
  obtain ⟨X,hx,h₀,h₁⟩ := hh.col
  nth_rw 1 [←h₀,←h₁]
  exact d.dark_column hi p.at_k hx (d.val_same 0)

omit p in
def trif (u v s : V F₃) : M F₃ := of ![-u,v,-s]

omit p in
theorem trif_eq (x : V F₃) : trif u v s *ᵥ x = ![-(x ⬝ᵥ u),x ⬝ᵥ v,-(x ⬝ᵥ s)] := by
  ext m
  fin_cases m
  · exact (neg_dotProduct u x).trans (congrArg (-·) (dotProduct_comm u x))
  · exact dotProduct_comm v x
  exact (neg_dotProduct s x).trans (congrArg (-·) (dotProduct_comm s x))

theorem dark_image (hh : d.Generator k v s) (hi : o₀ ∈ h.dark) (hn : h.x o₀ ⬝ᵥ v ≠ 0) :
    d.coeffs o₀ ∈ cPart (trif u v s) := by
  apply member_col (y:=d.coeffs o₀ 1 • h.x o₀) hn
  rw [mulVec_smul,trif_eq]
  ext m
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  fin_cases m
  · change _ * d.coeffs o₀ 0 = _ * -(h.x o₀ ⬝ᵥ u)
    linear_combination p.dark_scalar hi
  · exact mul_comm _ _
  change _ * d.coeffs o₀ 2 = _ * -(h.x o₀ ⬝ᵥ s)
  linear_combination p.dark_second hh hi

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem dark_inside : ∃ o₀ ∈ h.dark, h.x o₀ ⬝ᵥ v = 0 := by
  obtain ⟨s,hs⟩ := p.generator
  by_contra! hne
  apply h.x_ne p.at_j.1
  apply d.full_range (X:=trif u v s) (fun o₀ ho => p.dark_image hs ho (hne o₀ ho))
  rw [trif_eq,p.ju,p.jv,p.js hs,neg_zero]
  ext m
  fin_cases m <;> rfl

theorem outside : h.x i ⬝ᵥ v ≠ 0 := by
  intro hn
  obtain ⟨o₀,ho,he⟩ := p.dark_inside
  apply h.light_away (L:=normal (F₃ ∙ v)) p.at_i p.at_j p.off _ _
    (normal_two p.v_ne).le ho
  all_goals rw [dot_at_line,dotProduct_comm]
  all_goals first | assumption | exact p.jv

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

namespace Normal

variable {d : Frame h} (p : d.Normal i r v u g)
include p

theorem row_plus (x : V F₃) : Row.plus d.C₀ x = (x ⬝ᵥ v) • r := by
  rw [Row.plus,p.row_C,add_sub_cancel]

theorem P_test (x w : V F₃) :
    (x ᵥ* d.P w) ⬝ᵥ v = (r ⬝ᵥ d.P w *ᵥ v) * (x ⬝ᵥ v) := by
  rw [←dotProduct_mulVec]
  nth_rw 1 [(p.P_eigen _).1]
  rw [dotProduct_smul,smul_eq_mul]

theorem H_test (x w : V F₃) :
    (x ᵥ* d.H w) ⬝ᵥ v = (g ⬝ᵥ d.H w *ᵥ v) * (x ⬝ᵥ v) := by
  rw [←dotProduct_mulVec]
  nth_rw 1 [(p.H_eigen _).1]
  rw [dotProduct_smul,smul_eq_mul]

theorem graph_first (ht : d.Graph i (d.coord 0) y w x) :
    (y ⬝ᵥ d.r 0) * (x ⬝ᵥ v) = (r ⬝ᵥ d.P w *ᵥ v) * (h.x i ⬝ᵥ v) := by
  have he := congrArg (· ⬝ᵥ v) ht.first
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,p.P_test,←C₀,
    p.col_uv,smul_zero,sub_zero,smul_eq_mul] at he
  exact he.symm

theorem graph_second (ht : d.Graph i (d.coord 0) y w x) :
    (y ⬝ᵥ d.r 1) * (x ⬝ᵥ v) = d.values w 1 * (h.x i ⬝ᵥ v) := by
  have he := congrArg (· ⬝ᵥ v) ht.second
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,←C₀,
    p.col_uv,sub_zero,smul_eq_mul,smul_eq_mul] at he
  exact he.symm

theorem graph_third (ht : d.Graph i (d.coord 0) y w x) :
    (y ⬝ᵥ d.r 2) * (x ⬝ᵥ v) =
      -(d.values w 2 + g ⬝ᵥ d.H w *ᵥ v) * (h.x i ⬝ᵥ v) := by
  have he := congrArg (· ⬝ᵥ v) ht.third
  rw [sub_dotProduct,neg_dotProduct,smul_dotProduct,smul_dotProduct,←C₀,
    p.row_plus,smul_dotProduct,p.rv,p.H_test,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at he
  rw [←he]
  ring

end Normal

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem screen : ∃ y, h.Screen i y := h.screen (h.heavy p.group.trio.center)

theorem second (he : h.Screen i y) : y ⬝ᵥ d.r 1 ≠ 0 := by
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 1)
  have ht := p.graph_second hx
  intro hn
  rw [hn,zero_mul,d.val_same,one_mul] at ht
  exact p.outside ht.symm

theorem on_two (he : h.Screen i y) (hx : d.Graph i (d.coord 0) y (d.coord 2) x) :
    x ⬝ᵥ v = 0 := by
  have ht := p.graph_second hx
  rw [d.val_off (show (2 : Axis) ≠ 1 by decide),zero_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (p.second he)

theorem P_two : r ⬝ᵥ d.P (d.coord 2) *ᵥ v = 0 := by
  obtain ⟨y,he⟩ := p.screen
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 2)
  have ht := p.graph_first hx
  rw [p.on_two he hx,mul_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right p.outside

theorem H_two : g ⬝ᵥ d.H₂ *ᵥ v = -1 := by
  obtain ⟨y,he⟩ := p.screen
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 2)
  have ht := p.graph_third hx
  rw [p.on_two he hx,mul_zero,d.val_same] at ht
  have hm := neg_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right p.outside)
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hm)

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem P_row : r ᵥ* d.P (d.coord 2) = 0 := by
  have he := (p.P_eigen (d.coord 2)).2
  rwa [p.P_two,zero_smul] at he

theorem gH : g ᵥ* d.H₂ = -g := by
  have he := (p.H_eigen (d.coord 2)).2
  rwa [←H₂,p.H_two,neg_one_smul] at he

theorem top (hh : d.Generator k v s) :
    d.S (d.coord 2) = -dy s g ∧ d.H₂ = -dy v g := by
  obtain ⟨a,hs,hv⟩ := hh.top
  have he := p.gH
  rw [hv,dy,vecMul_vecMulVec,p.gv,one_smul] at he
  rw [hs,hv,he,dy,dy,dy,dy,vecMulVec_neg,vecMulVec_neg]
  exact ⟨rfl,rfl⟩

theorem sum (hh : d.Generator k v s) : 1 + d.B₀ * d.P (d.coord 2) = dy v g := by
  obtain ⟨b,hb⟩ := hh.sum
  have he := congrArg (g ᵥ* ·) hb
  rw [vecMul_add,vecMul_one,←vecMul_vecMul,p.gB,zero_vecMul,add_zero,dy,vecMul_vecMulVec,
    p.gv,one_smul] at he
  rwa [he]

theorem P_inside (hh : d.Generator k v s) (hx : x ⬝ᵥ v = 0) :
    x ᵥ* d.P (d.coord 2) = -(x ᵥ* d.B₀) := by
  have he := congrArg ((x ᵥ* d.B₀) ᵥ* ·) (p.sum hh)
  rw [vecMul_add,vecMul_one,←vecMul_vecMul (x ᵥ* d.B₀),p.row_BB,hx,zero_smul,sub_zero,
    dy,vecMul_vecMulVec,←dotProduct_mulVec,p.Bv,dotProduct_zero,zero_smul] at he
  exact eq_neg_of_add_eq_zero_right he

omit p in
def skew (_d : Frame h) (i : I) (v r : V F₃) : V F₃ := h.x i - (h.x i ⬝ᵥ v) • r

theorem skew_v : skew d i v r ⬝ᵥ v = 0 := by
  rw [skew,sub_dotProduct,smul_dotProduct,p.rv,smul_eq_mul,mul_one,sub_self]

omit p in
theorem skew_zero (hx : skew d i v r = 0) : h.x i = (h.x i ⬝ᵥ v) • r :=
  sub_eq_zero.mp hx

theorem skew_B (hh : d.Generator k v s) : h.x i ᵥ* d.P (d.coord 2) = -(skew d i v r ᵥ* d.B₀) := by
  have he := p.P_inside hh p.skew_v
  nth_rw 1 [skew,sub_vecMul,smul_vecMul,p.P_row,smul_zero,sub_zero] at he
  exact he

theorem cross_first (hh : d.Generator k v s) (ht : d.Graph i (d.coord 0) y (d.coord 2) x) :
    -(skew d i v r ᵥ* d.B₀) = (y ⬝ᵥ d.r 0) • x := by
  have he := ht.first
  rwa [d.val_off (show (2 : Axis) ≠ 0 by decide),zero_smul,sub_zero,p.skew_B hh] at he

theorem cross_second (hh : d.Generator k v s) (ht : d.Graph i (d.coord 0) y (d.coord 2) x) :
    (h.x i ⬝ᵥ s) • (r - g) = (y ⬝ᵥ d.r 1) • x := by
  have he := ht.second
  rwa [d.val_off (show (2 : Axis) ≠ 1 by decide),zero_smul,zero_sub,(p.top hh).1,
    vecMul_neg,neg_vecMul,neg_neg,dy,vecMul_vecMulVec,smul_vecMul,←C₀,p.row_C,p.gv,one_smul] at he

theorem cross_third (hh : d.Generator k v s) (ht : d.Graph i (d.coord 0) y (d.coord 2) x) :
    -skew d i v r = (y ⬝ᵥ d.r 2) • x := by
  have he := ht.third
  rw [d.val_same,one_smul,←H₂,(p.top hh).2,vecMul_neg,dy,vecMul_vecMulVec,←C₀,p.row_plus,
    neg_dotProduct,smul_dotProduct,p.gv,smul_eq_mul,mul_one,neg_smul,sub_neg_eq_add] at he
  rw [←he,skew,neg_sub,sub_eq_neg_add]

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

namespace Normal

variable {d : Frame h} (p : d.Normal i r v u g)
include p

theorem zero_le : Row.eig d.C₀ 0 ≤ F₃ ∙ r := by
  intro x hx
  have he := Row.zero.mp hx
  rw [p.row_C,sub_eq_zero] at he
  exact mem_span_singleton.mpr ⟨_,he⟩

theorem no_center (hj : h.Heavy j) : h.x j ≠ (h.x j ⬝ᵥ v) • r := by
  intro hn
  apply d.no_zero_line p.solo hj
  · rw [Row.zero,p.row_C,sub_eq_zero]
    exact hn.symm
  exact (finrank_mono p.zero_le).trans (finrank_span_singleton p.r_ne).le

end Normal

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem skew_ne : skew d i v r ≠ 0 :=
  fun hx => p.no_center (h.heavy p.group.trio.center) (skew_zero hx)

theorem product_ne (hh : d.Generator k v s) : (h.x i ⬝ᵥ s) • (r - g) ≠ 0 := by
  obtain ⟨y,hy⟩ := p.screen
  obtain ⟨x,hx⟩ := d.graph p.pivot hy (d.coord 2)
  rw [p.cross_second hh hx]
  intro hn
  have he := p.cross_third hh hx
  rw [(smul_eq_zero.mp hn).resolve_left (p.second hy),smul_zero,neg_eq_zero] at he
  exact p.skew_ne he

theorem test_s (hh : d.Generator k v s) : h.x i ⬝ᵥ s ≠ 0 :=
  (smul_ne_zero_iff.mp (p.product_ne hh)).1

theorem s_ne (hh : d.Generator k v s) : s ≠ 0 := by
  intro hn
  apply p.test_s hh
  rw [hn,dotProduct_zero]

theorem rg : r ≠ g := by
  obtain ⟨s,hs⟩ := p.generator
  exact sub_ne_zero.mp (smul_ne_zero_iff.mp (p.product_ne hs)).2

theorem left_commute (hh : d.Generator k v s) :
    r ⬝ᵥ d.S (d.coord 2) *ᵥ u = -(r ⬝ᵥ s) := by
  have he := (p.S_eigen (d.coord 2)).2
  have ht := congrArg (· ⬝ᵥ v) he
  nth_rw 1 [(p.top hh).1] at ht
  rw [vecMul_neg,dy,vecMul_vecMulVec,neg_dotProduct,smul_dotProduct,smul_dotProduct,
    p.gv,p.rv,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ht
  exact ht.symm

theorem rs (hh : d.Generator k v s) : r ⬝ᵥ s = 0 := by
  have he := (p.S_eigen (d.coord 2)).2
  rw [p.left_commute hh,(p.top hh).1,vecMul_neg,dy,vecMul_vecMulVec,neg_smul,
    neg_inj] at he
  by_contra hn
  exact p.rg (smul_right_injective _ hn he.symm)

theorem gu : g ⬝ᵥ u = 0 := by
  obtain ⟨s,hh⟩ := p.generator
  have he := (p.S_eigen (d.coord 2)).1
  rw [p.left_commute hh,p.rs hh,neg_zero,zero_smul,(p.top hh).1,
    neg_mulVec,dy_project,neg_eq_zero] at he
  exact (smul_eq_zero.mp he).resolve_right (p.s_ne hh)

theorem uv : u ≠ v := by
  intro hn
  have he := p.gu
  rw [hn,p.gv] at he
  exact one_ne_zero he

end Ordered

end Frame

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem normal_pair (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0) :
    u ∈ normal (F₃ ∙ x ⊔ F₃ ∙ y) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  rw [dotProduct_add,dot_at_line.mpr hx _ ha,dot_at_line.mpr hy _ hb,add_zero]

theorem common_normal (ha : Apart F₃ x y) (hu : u ≠ 0) (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0)
    (hx' : x ⬝ᵥ v = 0) (hy' : y ⬝ᵥ v = 0) : v ∈ F₃ ∙ u := by
  have he := normal_dim (F₃ ∙ x ⊔ F₃ ∙ y)
  rw [ha.dim] at he
  rw [←line_of_mem (normal_pair hx hy) hu (by omega)]
  exact normal_pair hx' hy'

theorem axis_apart (hx : x ≠ 0) (hz : x ⬝ᵥ v = 0) (hy : y ⬝ᵥ v ≠ 0) :
    Apart F₃ x y :=
  apart_test (v:=v) hx ((dotProduct_comm _ _).trans hz) (by rwa [dotProduct_comm])

end

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem light_apart (hi : i ∈ h.light) (hj : j ∈ h.dark) : Apart F₃ (h.x i) (h.x j) := by
  obtain ⟨q,hq⟩ := h.has_plane
  exact axis_apart (h.x_ne hi.1) (h.light_axis hq hi) (h.dark_axis hq hj)

end Board

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem scale (hh : d.Generator k v s) : ∃ α : F₃, α ≠ 0 ∧ s = α • (u - v) := by
  have ha := axis_apart (h.x_ne p.at_j.1) p.jv (show r ⬝ᵥ v ≠ 0 by rw [p.rv]; exact one_ne_zero)
  have he := common_normal ha (sub_ne_zero.mpr p.uv)
    (by rw [dotProduct_sub,p.ju,p.jv,sub_self]) (by rw [dotProduct_sub,p.ru,p.rv,sub_self])
    (p.js hh) (p.rs hh)
  obtain ⟨α,hα⟩ := mem_span_singleton.mp he
  refine ⟨α,?_,hα.symm⟩
  intro hn
  rw [hn,zero_smul] at hα
  exact p.s_ne hh hα.symm

theorem scalar_B : ∃ β : F₃, β ≠ 0 ∧ d.B₀ *ᵥ u = β • u := by
  have ha := axis_apart (h.x_ne p.at_j.1) p.jv (show g ⬝ᵥ v ≠ 0 by rw [p.gv]; exact one_ne_zero)
  obtain ⟨y,hy,_⟩ := p.slot
  have hx : h.x j ⬝ᵥ d.B₀ *ᵥ u = 0 := by
    rw [dotProduct_mulVec,d.slot_B hy,smul_dotProduct,p.ju,smul_zero]
  have hg : g ⬝ᵥ d.B₀ *ᵥ u = 0 := by rw [dotProduct_mulVec,p.gB,zero_dotProduct]
  obtain ⟨β,hβ⟩ := mem_span_singleton.mp (common_normal ha p.u_ne p.ju p.gu hx hg)
  refine ⟨β,?_,hβ.symm⟩
  intro hn
  rw [hn,zero_smul] at hβ
  have he := p.col_BB u
  rw [←hβ,mulVec_zero,p.gu,zero_smul,sub_zero] at he
  exact p.u_ne he.symm

theorem dark_u (hx : o₀ ∈ h.dark) (hz : h.x o₀ ⬝ᵥ v = 0) : h.x o₀ ⬝ᵥ u ≠ 0 := by
  intro hn
  obtain ⟨α,hα⟩ := mem_span_singleton.mp (common_normal (h.light_apart p.at_j hx)
    p.v_ne p.jv hz p.ju hn)
  have he := p.gu
  rw [←hα,dotProduct_smul,p.gv,smul_eq_mul,mul_one] at he
  rw [he,zero_smul] at hα
  exact p.u_ne hα.symm

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

namespace Normal

variable {d : Frame h} (p : d.Normal i r v u g)
include p

theorem response_u (hb : d.B₀ *ᵥ u = β • u) (hj : j ∈ h.dark) :
    (d.coeffs j 0 + d.coeffs j 1 + β * d.coeffs j 2) * (h.x j ⬝ᵥ u) = 0 := by
  have he := congrArg (· ⬝ᵥ u) (p.dark_response hj)
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    p.ru,←dotProduct_mulVec,hb,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_one,zero_dotProduct] at he
  linear_combination he

theorem scalar_u (hb : d.B₀ *ᵥ u = β • u) (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ u ≠ 0) :
    d.coeffs j 0 + d.coeffs j 1 + β * d.coeffs j 2 = 0 :=
  (mul_eq_zero.mp (p.response_u hb hj)).resolve_right hn

omit p in
theorem scalar_fail (d : Frame h) (β : F₃) :
    ∃ j ∈ h.dark, d.coeffs j 0 + d.coeffs j 1 + β * d.coeffs j 2 ≠ 0 := by
  by_contra! hne
  have he := d.coeff_total (t:=![1,1,β]) (by
    intro j hj
    rw [dotProduct,Fin.sum_univ_three]
    change _ * 1 + _ * 1 + _ * β = 0
    rw [mul_one,mul_one,mul_comm _ β,hne j hj])
  exact one_ne_zero (show (1 : F₃) = 0 from congrFun he 0)

end Normal

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem dark_second_zero (hi : o₀ ∈ h.dark) (hz : h.x o₀ ⬝ᵥ v = 0) : d.coeffs o₀ 1 = 0 := by
  have he := p.dark_scalar hi
  rw [hz,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right (p.dark_u hi hz)

theorem dark_lead (hb : d.B₀ *ᵥ u = β • u) (hi : o₀ ∈ h.dark) (hz : h.x o₀ ⬝ᵥ v = 0) :
    d.coeffs o₀ = d.coeffs o₀ 2 • ![-β,0,1] := by
  have he := p.scalar_u hb hi (p.dark_u hi hz)
  have hn := p.dark_second_zero hi hz
  rw [hn,add_zero] at he
  ext m
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases m
  · change d.coeffs o₀ 0 = d.coeffs o₀ 2 * -β
    linear_combination he
  · change d.coeffs o₀ 1 = d.coeffs o₀ 2 * 0
    rw [hn,mul_zero]
  exact (mul_one _).symm

theorem dark_last (hb : d.B₀ *ᵥ u = β • u) (hi : o₀ ∈ h.dark) (hz : h.x o₀ ⬝ᵥ v = 0) :
    d.coeffs o₀ 2 ≠ 0 := by
  intro hn
  have he := p.scalar_u hb hi (p.dark_u hi hz)
  have ht := p.dark_second_zero hi hz
  rw [ht,hn,mul_zero,add_zero,add_zero] at he
  exact d.coeff_not_pair hi he ht

theorem dark_unique (hb : d.B₀ *ᵥ u = β • u)
    (hi : i₀ ∈ h.dark) (hz : h.x i₀ ⬝ᵥ v = 0)
    (hj : i₁ ∈ h.dark) (ha : h.x i₁ ⬝ᵥ v = 0) : i₀ = i₁ := by
  apply d.coeff_injective_dark hi hj
  rw [p.dark_lead hb hi hz,p.dark_lead hb hj ha]
  exact mem_span_singleton.mpr ⟨d.coeffs i₀ 2 * (d.coeffs i₁ 2)⁻¹,by
    rw [←smul_smul,inv_smul_smul₀ (p.dark_last hb hj ha)]⟩

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem dark_both (hb : d.B₀ *ᵥ u = β • u) :
    ∃ o₀ ∈ h.dark, h.x o₀ ⬝ᵥ v ≠ 0 ∧ h.x o₀ ⬝ᵥ u ≠ 0 := by
  obtain ⟨i₀,hi,hz⟩ := p.dark_inside
  obtain ⟨i₁,hj,hji,ha⟩ := d.another hi 0
  have hn : h.x i₁ ⬝ᵥ v ≠ 0 := fun hh => hji (p.dark_unique hb hj hh hi hz)
  refine ⟨i₁,hj,hn,?_⟩
  intro hx
  have he := p.dark_scalar hj
  rw [hx,mul_zero,add_zero] at he
  exact mul_ne_zero ha hn he

theorem dark_ratio (hh : d.Generator k v s) (hs : s = α • (u - v))
    (hi : o₀ ∈ h.dark) (hz : h.x o₀ ⬝ᵥ v ≠ 0) :
    d.coeffs o₀ 2 = α * (d.coeffs o₀ 0 + d.coeffs o₀ 1) := by
  have he := p.dark_second hh hi
  rw [hs,dotProduct_smul,dotProduct_sub,smul_eq_mul] at he
  apply mul_right_cancel₀ hz
  linear_combination he - α * p.dark_scalar hi

theorem mismatch (hb : d.B₀ *ᵥ u = β • u) (hh : d.Generator k v s)
    (hs : s = α • (u - v)) : 1 + β * α ≠ 0 := by
  intro hn
  obtain ⟨o₀,hi,he⟩ := Normal.scalar_fail d β
  apply he
  by_cases hz : h.x o₀ ⬝ᵥ v = 0
  · exact p.scalar_u hb hi (p.dark_u hi hz)
  rw [p.dark_ratio hh hs hi hz]
  linear_combination (d.coeffs o₀ 0 + d.coeffs o₀ 1) * hn

theorem dark_drop (hb : d.B₀ *ᵥ u = β • u) (hh : d.Generator k v s)
    (hs : s = α • (u - v)) (hi : o₀ ∈ h.dark)
    (hz : h.x o₀ ⬝ᵥ v ≠ 0) (hn : h.x o₀ ⬝ᵥ u ≠ 0) :
    d.coeffs o₀ 0 = -d.coeffs o₀ 1 ∧ d.coeffs o₀ 2 = 0 := by
  have he := p.scalar_u hb hi hn
  have ht := p.dark_ratio hh hs hi hz
  have ha : d.coeffs o₀ 0 + d.coeffs o₀ 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (p.mismatch hb hh hs)
    linear_combination he - β * ht
  rw [ha,mul_zero] at ht
  exact ⟨eq_neg_of_add_eq_zero_left ha,ht⟩

end Ordered

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

namespace Normal

variable {d : Frame h} (p : d.Normal i r v u g)
include p

theorem dark_shift (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0)
    (ht : d.coeffs j 0 = -d.coeffs j 1) (hh : d.coeffs j 2 = 0) :
    h.x j = (h.x j ⬝ᵥ u) • r := by
  have he := p.dark_response hj
  rw [ht,hh,neg_smul,zero_smul,add_zero,neg_add_eq_zero,←smul_smul] at he
  exact smul_right_injective _ (p.dark_v hj hn) he

theorem dark_eigen (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0)
    (ht : d.coeffs j 0 = -d.coeffs j 1) (hh : d.coeffs j 2 = 0) :
    h.x j ᵥ* d.P (d.coord 1) = h.x j := by
  have he := d.dark_bottom hj (d.coord 1)
  rw [ht,hh,neg_smul,zero_smul,add_zero,neg_add_eq_zero,d.val_same,one_smul] at he
  exact smul_right_injective _ (p.dark_v hj hn) he

theorem dark_full (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0)
    (he : h.x j ⬝ᵥ u ≠ 0) (ht : d.coeffs j 0 = -d.coeffs j 1) (hh : d.coeffs j 2 = 0) :
    r ⬝ᵥ d.P (d.coord 1) *ᵥ v = 1 := by
  have ha := p.dark_eigen hj hn ht hh
  rw [p.dark_shift hj hn ht hh,smul_vecMul] at ha
  have hr := smul_right_injective _ he ha
  rw [dotProduct_mulVec,hr,p.rv]

end Normal

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I} {s : V F₃}

namespace Ordered

variable {d : Frame h} (p : d.Ordered i j k l r v u g)
include p

theorem full : r ⬝ᵥ d.P (d.coord 1) *ᵥ v = 1 := by
  obtain ⟨β,_,hb⟩ := p.scalar_B
  obtain ⟨s,hh⟩ := p.generator
  obtain ⟨α,_,hs⟩ := p.scale hh
  obtain ⟨o₀,hi,hv,hu⟩ := p.dark_both hb
  obtain ⟨ht,he⟩ := p.dark_drop hb hh hs hi hv hu
  exact p.dark_full hi hv hu ht he

theorem equal (he : h.Screen i y) : y ⬝ᵥ d.r 0 = y ⬝ᵥ d.r 1 := by
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 1)
  have h₀ := p.graph_first hx
  have h₁ := p.graph_second hx
  rw [p.full,one_mul] at h₀
  rw [d.val_same,one_mul] at h₁
  exact mul_right_cancel₀ (right_ne_zero_of_mul (h₁ ▸ p.outside)) (h₀.trans h₁.symm)

theorem product (hh : d.Generator k v s) (hb : d.B₀ *ᵥ u = β • u) :
    -(β * (skew d i v r ⬝ᵥ u)) = h.x i ⬝ᵥ s := by
  obtain ⟨y,hy⟩ := p.screen
  obtain ⟨x,hx⟩ := d.graph p.pivot hy (d.coord 2)
  have he := p.cross_first hh hx
  rw [p.equal hy,←p.cross_second hh hx] at he
  have ht := congrArg (· ⬝ᵥ u) he
  rw [neg_dotProduct,←dotProduct_mulVec,hb,dotProduct_smul,smul_dotProduct,
    sub_dotProduct,p.ru,p.gu,sub_zero,smul_eq_mul,smul_eq_mul,mul_one] at ht
  exact ht

theorem square_B (hb : d.B₀ *ᵥ u = β • u) : β * β = 1 := by
  have he := p.col_BB u
  rw [hb,mulVec_smul,hb,p.gu,zero_smul,sub_zero,smul_smul] at he
  exact smul_left_injective F₃ p.u_ne (he.trans (one_smul _ _).symm)

theorem skew_u (hs : s = α • (u - v)) :
    h.x i ⬝ᵥ s = α * (skew d i v r ⬝ᵥ u) := by
  rw [hs,skew,sub_dotProduct,smul_dotProduct,p.ru,smul_eq_mul,mul_one,
    dotProduct_smul,dotProduct_sub,smul_eq_mul]

theorem impossible : False := by
  obtain ⟨β,_,hb⟩ := p.scalar_B
  obtain ⟨s,hh⟩ := p.generator
  obtain ⟨α,_,hs⟩ := p.scale hh
  have he := p.product hh hb
  rw [p.skew_u hs,←neg_mul] at he
  have hn := p.test_s hh
  rw [p.skew_u hs] at hn
  have ha := mul_right_cancel₀ (right_ne_zero_of_mul hn) he
  apply p.mismatch hb hh hs
  rw [←ha,mul_neg,p.square_B hb,add_neg_cancel]

end Ordered

end Frame

end

end Lemmata.MatmulRank23.Ternary.Cp
