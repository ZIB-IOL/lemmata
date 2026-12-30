module

public import Lemmata.MatmulRank23.Ternary.ThreeOnNine2

/-!
# Three block tests on nine positions (3 of 3)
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

theorem solo_uneven (hi : d.Solo i) (ht : h.Uneven i j k l) : False := by
  obtain ⟨e,r,v,u,g,p⟩ := d.ordered hi ht
  exact p.impossible

theorem low_miss (hp : d.pivot i z 0) (ht : h.Uneven i j k l)
    (hl : (d.H z).rank < 2) : h.weight (d.coord 1) j = 0 := by
  by_contra hn
  let a := h.weight (d.coord 2) j / h.weight (d.coord 1) j
  let w := d.coord 2 - a • d.coord 1
  have hw : h.weight w j = 0 := by
    rw [h.weight_sub,show a = _ from rfl,div_mul_cancel₀ _ hn,sub_self]
  apply not_le.mpr hl (d.uneven_rank_B hp ht hw ?_)
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,d.val_same,
    d.val_off (show (1 : Axis) ≠ 2 by decide),smul_zero,sub_zero]
  exact one_ne_zero

theorem pair_common_rows (hp : d.PairCase i z) (ht : h.Uneven i j k l)
    (hl : (d.H z).rank < 2) :
    ∃ x y r, d.S (d.coord 1) = dy x r ∧ d.H (d.coord 1) = dy y r := by
  obtain ⟨X,_,a,ha⟩ := d.uneven_rank hp.pivot ht (d.low_miss hp.pivot ht hl)
  have he := ha 1 0
  have hf := ha 2 0
  have h₀ := d.val_off (show (1 : Axis) ≠ 0 by decide)
  rw [d.left_top,h₀,zero_smul,sub_zero] at he
  rw [d.right_top,h₀,zero_smul,sub_zero] at hf
  exact ⟨_,_,_,he,hf⟩

theorem projected_axis (hp : d.PairCase i z) (he : h.Screen i y) (hy : y ⬝ᵥ d.r 2 = 1) :
    d.X₀ i z ᵥ* d.S (d.coord 1) = -d.X₀ i z := by
  have ht := (d.projected_graph hp he hy (d.coord 1)).2
  rwa [d.val_same,d.val_off (show (1 : Axis) ≠ 2 by decide),mul_zero,sub_zero,
    neg_one_smul] at ht

theorem projected_row (hp : d.PairCase i z) (he : h.Screen i y) (hy : y ⬝ᵥ d.r 2 = 1)
    (hx : d.X₀ i z ≠ 0) (hs : d.S (d.coord 1) = dy u r) :
    r ∈ Row.eig (d.P z) (-1) := by
  have ht := d.projected_axis hp he hy
  rw [hs,dy,vecMul_vecMulVec] at ht
  have hn : d.X₀ i z ⬝ᵥ u ≠ 0 := by
    intro ht'
    rw [ht',zero_smul,eq_neg_iff_add_eq_zero,zero_add] at ht
    exact hx ht
  rw [←Submodule.smul_mem_iff _ hn,ht]
  exact neg_mem (Row.minus_mem (d.pair_square hp) _)

theorem pair_uneven_rank (hp : d.PairCase i z) (ht : h.Uneven i j k l) :
    2 ≤ (d.H z).rank := by
  by_contra! hl
  obtain ⟨u,t,r,hs,hh⟩ := d.pair_common_rows hp ht hl
  have hj := h.uneven_heavy ht
  have hx := d.pair_minus_ne hp hj ht.trio.diff.ba
  obtain ⟨y,he,hy⟩ := d.entire_graph hp hx
  have hr := d.projected_row hp he hy hx hs
  obtain ⟨v,hv⟩ := d.graph hp.pivot he (d.coord 1)
  have hu := hv.third
  have hf := hv.second
  have h₀ := d.val_off (show (1 : Axis) ≠ 2 by decide)
  rw [h₀,zero_smul,neg_zero,hh,dy,vecMul_vecMulVec,
    Row.plus_zero.mpr (smul_mem _ _ hr),sub_zero,hy,one_smul] at hu
  rw [←hu,smul_zero,d.val_same,one_smul,hs,dy,vecMul_vecMulVec,
    smul_vecMul,Row.neg.mp hr,sub_eq_zero] at hf
  apply d.pair_mixed hp hj ht.trio.diff.ba (-1)
  rw [hf]
  exact smul_mem _ _ (neg_mem hr)

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem shifted (hc : C * C = 1) (hr : (1 + C).rank = 1) (he : B * (1 + C) = 0) :
    ∃ r v, 1 + C = -dy v r ∧ r ⬝ᵥ v = 1 ∧ B *ᵥ v = 0 := by
  obtain ⟨r,u,hn,_,_,hu⟩ := decompose hr
  have ht : r ᵥ* C = r := by
    have hh := congrArg (· * C) hu
    rw [add_mul,one_mul,hc,add_comm,hu,dy,vecMulVec_mul] at hh
    by_contra hm
    have hu' : u ≠ 0 := by
      intro hx
      rw [hu,hx,dy,zero_vecMulVec,Matrix.rank_zero] at hr
      omega
    apply dy_ne hu' (sub_ne_zero.mpr hm)
    rw [dy,vecMulVec_sub,←hh,sub_self]
  have hs := congrArg (r ᵥ* ·) hu
  rw [vecMul_add,vecMul_one,ht,dy,vecMul_vecMulVec] at hs
  have hl : r ⬝ᵥ u = -1 := by
    apply smul_left_injective F₃ hn
    dsimp only
    rw [←hs,show (-1 : F₃) = 1 + 1 from by decide,add_smul,one_smul]
  refine ⟨r,-u,?_,?_,?_⟩
  · rw [hu,dy,dy,neg_vecMulVec,neg_neg]
  · rw [dotProduct_neg,hl,neg_neg]
  rw [mulVec_neg,neg_eq_zero]
  by_contra hh
  rw [hu,dy,mul_vecMulVec] at he
  exact dy_ne hh hn he

end Row

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Duo (i : I) (z r v : V F₃) : Prop where
  pair : d.PairCase i z
  second : d.values z 1 = 1
  rank : (d.H z).rank = 2
  C : 1 + d.P z = -dy v r
  rv : r ⬝ᵥ v = 1
  Bv : d.H z *ᵥ v = 0

theorem pair_ranks (hp : d.PairCase i z) (hl : 2 ≤ (d.H z).rank) :
    (d.H z).rank = 2 ∧ (1 + d.P z).rank = 1 := by
  have he := Row.row_rank (show 1 + d.P z ≠ 0 from
    fun hw => d.pair_positive hp (eq_neg_of_add_eq_zero_right hw))
  rw [rPart_dim] at he
  have ht := rank_total (d.pair_kernel hp)
  constructor <;> omega

theorem pair_scale_middle (hp : d.PairCase i z) :
    ∃ e : Frame h, e.PairCase i z ∧ e.values z 1 = 1 ∧ e.H z = d.H z := by
  let a := (![1,(d.values z 1)⁻¹,1] : V F₃)
  have hn : ∀ m, a m ≠ 0 := by
    intro m
    fin_cases m
    · exact one_ne_zero
    · exact inv_ne_zero hp.second
    exact one_ne_zero
  let e := d.scale a hn
  have he : e.values z 1 = 1 := by
    rw [d.scale_values,show a 1 = (d.values z 1)⁻¹ from rfl,inv_mul_cancel₀ hp.second]
  refine ⟨e,⟨?_,by rw [he];exact one_ne_zero⟩,he,?_⟩
  · apply e.pivot_of hp.pivot.toSeed
    rw [d.scale_values,d.pivot_value hp.pivot,show a 0 = 1 from rfl,one_mul]
  rw [H,d.scale_M₀,show a 2 = 1 from rfl,one_smul]

theorem duo (hp : d.PairCase i z) (hl : 2 ≤ (d.H z).rank) :
    ∃ e : Frame h, ∃ r v, e.Duo i z r v := by
  obtain ⟨e,he,hs,hb⟩ := d.pair_scale_middle hp
  obtain ⟨hr,ht⟩ := e.pair_ranks he (hb.symm ▸ hl)
  obtain ⟨r,v,hc,hv,hv'⟩ := Row.shifted (e.pair_square he) ht (e.pair_kernel he)
  exact ⟨e,r,v,he,hs,hr,hc,hv,hv'⟩

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Duo

variable {d : Frame h} (p : d.Duo i z r v)
include p

theorem pivot : d.pivot i z 0 := p.pair.pivot
theorem center : h.Exceptional i := p.pivot.center
theorem live : i ∈ h.light := p.center.live
theorem heavy : h.Heavy i := h.heavy p.center
theorem first : d.values z 0 = 1 := d.pivot_value p.pivot
theorem square : d.P z * d.P z = 1 := d.pair_square p.pair
theorem S_eq : d.S z = d.P z := by rw [d.pair_second p.pair,p.second,one_smul]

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

theorem row_plus (x : V F₃) : Row.plus (d.P z) x = -((x ⬝ᵥ v) • r) := by
  have he := congrArg (x ᵥ* ·) p.C
  rw [vecMul_add,vecMul_one,vecMul_neg,dy,vecMul_vecMulVec] at he
  exact he

theorem row_C (x : V F₃) : x ᵥ* d.P z = -((x ⬝ᵥ v) • r) - x :=
  eq_sub_of_add_eq' (p.row_plus x)

theorem inside : x ∈ Row.eig (d.P z) (-1) ↔ x ⬝ᵥ v = 0 := by
  rw [←Row.plus_zero,p.row_plus,neg_eq_zero,smul_eq_zero]
  exact or_iff_left p.r_ne

theorem inside_dim : finrank F₃ (Row.eig (d.P z) (-1)) = 2 := by
  have he := Row.plus_dim (d.P z)
  rw [rPart_dim,(d.pair_ranks p.pair p.rank.ge).2] at he
  omega

theorem B_inside (x : V F₃) : x ᵥ* d.H z ∈ Row.eig (d.P z) (-1) :=
  d.pair_negative p.pair _

theorem B_cancel (hx : x ⬝ᵥ v = 0) : x ᵥ* d.H z ᵥ* d.H z = x := by
  obtain ⟨g,_,_,he⟩ := Row.complement p.rank (d.cube _ _ _) p.Bv p.rv
  have ht := congrArg (x ᵥ* ·) he
  rw [vecMul_sub,vecMul_one,dy,vecMul_vecMulVec,hx,zero_smul,sub_eq_zero] at ht
  rw [vecMul_vecMul,←ht]

theorem low_dim : finrank F₃ (Row.eig (d.P z) 1) ≤ 1 := by
  have he := Row.bound (d.P z) (show (1 : F₃) ≠ -1 by decide)
  rw [p.inside_dim] at he
  omega

theorem no_positive (hj : h.Heavy j) : h.x j ∉ Row.eig (d.P z) 1 :=
  fun hx => by have := d.pair_multi p.pair hj hx;have := p.low_dim;omega

theorem no_minus : d.X₀ i z ≠ 0 :=
  fun hx => p.no_positive p.heavy (Row.minus_zero.mp hx)

theorem screen : ∃ y, h.Screen i y ∧ y ⬝ᵥ d.r 2 = 1 :=
  d.entire_graph p.pair p.no_minus

theorem x_inside : d.X₀ i z ∈ Row.eig (d.P z) (-1) := Row.minus_mem p.square _

theorem fixed : d.X₀ i z ᵥ* d.P (d.coord 0) = -d.X₀ i z ∧
    d.X₀ i z ᵥ* d.S (d.coord 0) = 0 := by
  obtain ⟨y,hy,he⟩ := p.screen
  have ht := d.projected_graph p.pair hy he (d.coord 0)
  rwa [d.val_same,d.val_off (show (0 : Axis) ≠ 2 by decide),d.val_off
    (show (0 : Axis) ≠ 1 by decide),mul_zero,mul_zero,
    sub_zero,sub_zero,neg_zero,zero_smul,neg_one_smul] at ht

theorem P_eigen (w : V F₃) :
    d.P w *ᵥ v = (r ⬝ᵥ d.P w *ᵥ v) • v ∧ r ᵥ* d.P w = (r ⬝ᵥ d.P w *ᵥ v) • r := by
  apply Normal.diagonal p.rv
  rw [←neg_eq_iff_eq_neg.mpr p.C,mul_neg,neg_mul,mul_add,add_mul,mul_one,one_mul,
    d.pair_P_comm w z]

theorem S_eigen (w : V F₃) :
    d.S w *ᵥ v = (r ⬝ᵥ d.S w *ᵥ v) • v ∧ r ᵥ* d.S w = (r ⬝ᵥ d.S w *ᵥ v) • r := by
  apply Normal.diagonal p.rv
  rw [←neg_eq_iff_eq_neg.mpr p.C,mul_neg,neg_mul,mul_add,add_mul,mul_one,one_mul,
    d.pair_S_comm p.pair]

theorem H_eigen (w : V F₃) : d.H w *ᵥ v = (r ⬝ᵥ d.H w *ᵥ v) • v := by
  have he : d.H w *ᵥ v ∈ (d.H z).mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec]
    have hc : d.H z * d.H w = d.H w * d.H z := d.commute _ _ _ _ _
    rw [hc,←mulVec_mulVec,p.Bv,mulVec_zero]
  have hl := line_of_mem (show v ∈ (d.H z).mulVecLin.ker from p.Bv) p.v_ne (Row.right_null p.rank).le
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (hl.le he)
  rw [←ha,dotProduct_smul,p.rv,smul_eq_mul,mul_one]

theorem P_test (x w : V F₃) :
    (x ᵥ* d.P w) ⬝ᵥ v = (r ⬝ᵥ d.P w *ᵥ v) * (x ⬝ᵥ v) := by
  rw [←dotProduct_mulVec]
  nth_rw 1 [(p.P_eigen _).1]
  rw [dotProduct_smul,smul_eq_mul]

theorem S_test (x w : V F₃) :
    (x ᵥ* d.S w) ⬝ᵥ v = (r ⬝ᵥ d.S w *ᵥ v) * (x ⬝ᵥ v) := by
  rw [←dotProduct_mulVec]
  nth_rw 1 [(p.S_eigen _).1]
  rw [dotProduct_smul,smul_eq_mul]

theorem H_test (x w : V F₃) :
    (x ᵥ* d.H w) ⬝ᵥ v = (r ⬝ᵥ d.H w *ᵥ v) * (x ⬝ᵥ v) := by
  rw [←dotProduct_mulVec]
  nth_rw 1 [p.H_eigen]
  rw [dotProduct_smul,smul_eq_mul]

theorem dark_in (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0) :
    (d.coeffs j 0 - d.coeffs j 1) • h.x j + d.coeffs j 2 • (h.x j ᵥ* d.H z) = 0 := by
  have he := d.dark_top hj z
  rwa [p.first,one_smul,p.S_eq,Row.neg.mp (p.inside.mpr hy),
    smul_neg,←sub_eq_add_neg,←sub_smul] at he

theorem dark_last_zero (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 = 0) : d.coeffs j 0 = d.coeffs j 1 := by
  have he := p.dark_in hj hy
  rw [ht,zero_smul,add_zero] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right (h.x_ne hj.1))

theorem dark_diff (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 ≠ 0) : d.coeffs j 0 - d.coeffs j 1 ≠ 0 := by
  intro hn
  have he := p.dark_in hj hy
  rw [hn,zero_smul,zero_add] at he
  have hh := p.B_cancel hy
  rw [(smul_eq_zero.mp he).resolve_left ht,zero_vecMul] at hh
  exact h.x_ne hj.1 hh.symm

theorem dark_eigen (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 ≠ 0) : h.x j ∈ Row.eig (d.H z) 1 ∨ h.x j ∈ Row.eig (d.H z) (-1) := by
  let a := (d.coeffs j 2)⁻¹ * -(d.coeffs j 0 - d.coeffs j 1)
  have he : h.x j ᵥ* d.H z = a • h.x j := by
    rw [show a = (d.coeffs j 2)⁻¹ * _ from rfl,←smul_smul,neg_smul,
      ←eq_neg_of_add_eq_zero_right (p.dark_in hj hy),inv_smul_smul₀ ht]
  have hs := p.B_cancel hy
  rw [he,smul_vecMul,he,smul_smul] at hs
  have ha := smul_left_injective F₃ (h.x_ne hj.1) (hs.trans (one_smul _ _).symm)
  rcases (show ∀ a : F₃, a * a = 1 → a = 1 ∨ a = -1 from by decide) a ha with h₁|h₁
  · exact Or.inl (Row.mem.mpr (h₁ ▸ he))
  exact Or.inr (Row.mem.mpr (h₁ ▸ he))

end Duo

end Frame

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem span_full (hd : finrank F₃ L ≤ 2) (ha : Apart F₃ x y) (hx : x ∈ L) (hy : y ∈ L) :
    L = F₃ ∙ x ⊔ F₃ ∙ y :=
  (eq_of_le_of_finrank_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)) (hd.trans ha.dim.ge)).symm

theorem plane_subset (hd : finrank F₃ L ≤ 2) (ha : Apart F₃ x y) (hx : x ∈ L) (hy : y ∈ L)
    (hx' : x ∈ R) (hy' : y ∈ R) : L ≤ R := by
  rw [span_full hd ha hx hy]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr hx') ((span_singleton_le_iff_mem _ _).mpr hy')

theorem plane_sum (hd : finrank F₃ L ≤ 2) (ha : Apart F₃ x y) (hx : x ∈ L) (hy : y ∈ L)
    (hz : z ∈ L) : ∃ a b : F₃, z = a • x + b • y := by
  rw [span_full hd ha hx hy] at hz
  obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
  exact ⟨a,b,rfl⟩

end

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Duo

variable {d : Frame h} (p : d.Duo i z r v)
include p

theorem dark_eigen_one (ha : ∀ j ∈ h.dark, h.x j ⬝ᵥ v = 0)
    (hj : j ∈ h.dark) (hk : k ∈ h.dark) (hn : j ≠ k)
    (he : h.x j ∈ Row.eig (d.H z) α) (hf : h.x k ∈ Row.eig (d.H z) α) : False := by
  have ht := plane_subset p.inside_dim.le (d.dark_apart hj hk hn)
    (p.inside.mpr (ha j hj)) (p.inside.mpr (ha k hk)) he hf
  have hu : ∀ o₀ ∈ h.dark,
      d.coeffs o₀ 0 - d.coeffs o₀ 1 + d.coeffs o₀ 2 * α = 0 := by
    intro o₀ ho
    have hh := p.dark_in ho (ha o₀ ho)
    rw [Row.mem.mp (ht (p.inside.mpr (ha o₀ ho))),smul_smul,←add_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_right (h.x_ne ho.1)
  have hz := d.coeff_total (t:=![1,-1,α]) (by
    intro o₀ ho
    rw [dotProduct,Fin.sum_univ_three]
    change _ * 1 + _ * -1 + _ * α = 0
    rw [mul_one,mul_neg_one,←sub_eq_add_neg,hu o₀ ho])
  exact one_ne_zero (show (1 : F₃) = 0 from congrFun hz 0)

theorem dark_ray (ha : ∀ j ∈ h.dark, h.x j ⬝ᵥ v = 0) : ∃ j ∈ h.dark, d.coeffs j 2 = 0 := by
  by_contra! hne
  apply h.dark_four (L:=Row.eig (d.H z) 1) (fun _ hj _ hk hn => p.dark_eigen_one ha hj hk hn)
  intro j hj k hk hn he hf
  exact p.dark_eigen_one ha hj hk hn ((p.dark_eigen hj (ha j hj) (hne j hj)).resolve_left he)
    ((p.dark_eigen hk (ha k hk) (hne k hk)).resolve_left hf)

theorem ray_first (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 = 0) : d.coeffs j 0 ≠ 0 := by
  intro hn
  exact d.coeff_not_pair hj hn ((p.dark_last_zero hj hy ht).symm.trans hn)

theorem ray_vec (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 = 0) : d.coeffs j = d.coeffs j 0 • ![1,1,0] := by
  ext m
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases m
  · exact (mul_one _).symm
  · exact (p.dark_last_zero hj hy ht).symm.trans (mul_one _).symm
  exact ht.trans (mul_zero _).symm

theorem ray_only (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 = 0) (hk : k ∈ h.dark) (hz : h.x k ⬝ᵥ v = 0)
    (hu : d.coeffs k 2 = 0) : j = k := by
  apply d.coeff_injective_dark hj hk
  rw [p.ray_vec hj hy ht,p.ray_vec hk hz hu]
  exact mem_span_singleton.mpr ⟨d.coeffs j 0 * (d.coeffs k 0)⁻¹,by
    rw [←smul_smul,inv_smul_smul₀ (p.ray_first hk hz hu)]⟩

theorem ray_fixed (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0) (ht : d.coeffs j 2 = 0) :
    h.x j ᵥ* d.P (d.coord 0) = 0 ∧ h.x j ᵥ* d.S (d.coord 0) = -h.x j := by
  have he := d.dark_bottom hj (d.coord 0)
  have hf := d.dark_top hj (d.coord 0)
  have hn := p.ray_first hj hy ht
  rw [ht,zero_smul,add_zero,d.val_off (show (0 : Axis) ≠ 1 by decide),zero_smul,
    smul_zero,add_zero] at he
  rw [ht,zero_smul,add_zero,d.val_same,one_smul,←p.dark_last_zero hj hy ht,←smul_add] at hf
  exact ⟨(smul_eq_zero.mp he).resolve_left hn,
    eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hf).resolve_left hn)⟩

end Duo

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem dark_zero_sum (hj : j ∈ h.dark) :
    d.coeffs j 0 • (h.x j + h.x j ᵥ* d.P (d.coord 0)) +
      d.coeffs j 1 • (h.x j ᵥ* d.S (d.coord 0)) = 0 := by
  have he := d.dark_bottom hj (d.coord 0)
  have hf := d.dark_top hj (d.coord 0)
  rw [d.val_off (show (0 : Axis) ≠ 1 by decide),zero_smul,smul_zero,add_zero,
    d.val_off (show (0 : Axis) ≠ 2 by decide),zero_smul,neg_zero,zero_sub,smul_neg] at he
  rw [d.val_same,one_smul] at hf
  rw [smul_add]
  linear_combination (norm := abel) hf + he

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Duo

variable {d : Frame h} (p : d.Duo i z r v)
include p

theorem ray_apart (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0) (ht : d.coeffs j 2 = 0) :
    Apart F₃ (d.X₀ i z) (h.x j) := by
  refine ⟨p.no_minus,?_⟩
  intro hn
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hn
  have he := (p.ray_fixed hj hy ht).1
  rw [←ha,smul_vecMul,p.fixed.1,smul_neg,ha,neg_eq_zero] at he
  exact h.x_ne hj.1 he

theorem ray_other (hj : j ∈ h.dark) (hy : h.x j ⬝ᵥ v = 0)
    (ht : d.coeffs j 2 = 0) (hk : k ∈ h.dark) (hz : h.x k ⬝ᵥ v = 0)
    (hu : d.coeffs k 2 ≠ 0) : h.x k ∈ F₃ ∙ d.X₀ i z := by
  obtain ⟨a,b,ha⟩ := plane_sum p.inside_dim.le (p.ray_apart hj hy ht)
    p.x_inside (p.inside.mpr hy) (p.inside.mpr hz)
  have he := d.dark_zero_sum hk
  obtain ⟨hp,hs⟩ := p.ray_fixed hj hy ht
  rw [ha,add_vecMul,add_vecMul,smul_vecMul,smul_vecMul,smul_vecMul,smul_vecMul,
    hp,hs,p.fixed.1,p.fixed.2,smul_zero,smul_zero,add_zero,zero_add,smul_neg,
    smul_neg,add_right_comm,add_neg_cancel,zero_add,smul_neg,←sub_eq_add_neg,←sub_smul] at he
  have hb := (smul_eq_zero.mp he).resolve_left (p.dark_diff hk hz hu)
  rw [hb,add_zero] at ha
  exact mem_span_singleton.mpr ⟨_,ha.symm⟩

theorem dark_outside : ∃ j ∈ h.dark, h.x j ⬝ᵥ v ≠ 0 := by
  by_contra! ha
  obtain ⟨j,hj,ht⟩ := p.dark_ray ha
  have hh : ∀ k ∈ h.dark, h.x k ∉ F₃ ∙ d.X₀ i z → j = k := by
    intro k hk hn
    by_cases hz : d.coeffs k 2 = 0
    · exact p.ray_only hj (ha _ hj) ht hk (ha _ hk) hz
    exact (hn (p.ray_other hj (ha _ hj) ht hk (ha _ hk) hz)).elim
  apply h.dark_four (L:=F₃ ∙ d.X₀ i z)
  · intro k hk l hl hn he hf
    have ht := line_of_mem he (h.x_ne hk.1) (finrank_span_singleton p.no_minus).le
    exact (d.dark_apart hk hl hn).2 (ht.le hf)
  intro k hk l hl hn he hf
  exact hn ((hh k hk he).symm.trans (hh l hl hf))

end Duo

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

def wedge (x y : V F₃) := dy x y - dy y x

theorem wedge_zero (a : F₃) (x : V F₃) : wedge (a • x) x = 0 := by
  rw [wedge,dy,dy,smul_vecMulVec,vecMulVec_smul,sub_self]

theorem wedge_symm (he : wedge x y = 0) : wedge y x = 0 :=
  sub_eq_zero.mpr (sub_eq_zero.mp he).symm

theorem wedge_relation (hn : α ≠ 0 ∨ β ≠ 0) (he : α • x + β • y = 0) : wedge x y = 0 := by
  rcases hn with ha | hb
  · have hh : x = (α⁻¹ * -β) • y := by
      rw [←smul_smul,neg_smul,←eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ ha]
    rw [hh,wedge_zero]
  have hh : y = (β⁻¹ * -α) • x := by
    rw [←smul_smul,neg_smul,←eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ hb]
  rw [hh]
  exact wedge_symm (wedge_zero _ _)

theorem wedge_iff (hx : x ≠ 0) : wedge x y = 0 ↔ y ∈ F₃ ∙ x := by
  constructor
  · intro he
    obtain ⟨z,hz⟩ := dual_vector hx
    have ht := congrArg (· *ᵥ z) (sub_eq_zero.mp he)
    rw [dy_project,dy_project,hz,one_smul] at ht
    exact mem_span_singleton.mpr ⟨_,ht⟩
  rintro hh
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hh
  exact wedge_symm (wedge_zero _ _)

def quad (X Y : M F₃) (x : V F₃) := wedge (x ᵥ* X) (x ᵥ* Y)

theorem quad_smul (X Y : M F₃) (α : F₃) (x : V F₃) :
    quad X Y (α • x) = α • α • quad X Y x := by
  simp only [quad,wedge,smul_vecMul,dy,smul_vecMulVec,vecMulVec_smul,smul_sub]

theorem quad_mem (hx : x ≠ 0) (hy : x ∈ F₃ ∙ y)
    (he : quad X Y x = 0) : quad X Y y = 0 := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
  have hn := (smul_ne_zero_iff.mp hx).1
  rw [quad_smul] at he
  exact (smul_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hn)).resolve_left hn

theorem quad_complete (X Y : M F₃) (x y : V F₃) :
    quad X Y (x + y) + quad X Y (x - y) = -(quad X Y x + quad X Y y) := by
  have ht : ∀ a : M F₃, -a = a + a := by
    intro a
    rw [←neg_one_smul F₃,show (-1 : F₃) = 1 + 1 from by decide,add_smul,one_smul]
  rw [ht]
  simp only [quad,wedge,add_vecMul,sub_vecMul,dy,add_vecMulVec,vecMulVec_add,
    sub_vecMulVec,vecMulVec_sub]
  abel

theorem quad_plane (hx : quad X Y x = 0) (hy : quad X Y y = 0) (hz : z ≠ 0)
    (he : z ∈ F₃ ∙ (x + y) ∨ z ∈ F₃ ∙ (x - y)) (hh : quad X Y z = 0) :
    quad X Y (x + y) = 0 ∧ quad X Y (x - y) = 0 := by
  have ht := quad_complete X Y x y
  rw [hx,hy,add_zero,neg_zero] at ht
  rcases he with ha | ha
  · rw [quad_mem hz ha hh,zero_add] at ht
    exact ⟨quad_mem hz ha hh,ht⟩
  rw [quad_mem hz ha hh,add_zero] at ht
  exact ⟨ht,quad_mem hz ha hh⟩

end Row

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem off_symm (hj' : j ∈ h.s) (hj : j ∉ h.group i) : i ∉ h.group j := by
  intro hn
  have he := h.group_eq hn
  exact hj (he.le (h.point hj'))

theorem quad_complete (hd : h.Distinct i j k l) (hj : Row.quad X Y (h.x j) = 0)
    (hk : Row.quad X Y (h.x k) = 0) (hl : Row.quad X Y (h.x l) = 0) :
    Row.quad X Y (h.x i) = 0 := by
  have he := h.light_ratio hd.b hd.c hd.cb hd.d hd.db hd.dc
  have ht := Row.quad_plane hj hk (h.x_ne hd.d.1) he hl
  rcases h.light_ratio hd.b hd.c hd.cb hd.a (h.off_symm hd.b.1 hd.ba)
    (h.off_symm hd.c.1 hd.ca) with ha|ha
  · obtain ⟨a,ha⟩ := mem_span_singleton.mp ha
    rw [←ha,Row.quad_smul,ht.1,smul_zero,smul_zero]
  obtain ⟨a,ha⟩ := mem_span_singleton.mp ha
  rw [←ha,Row.quad_smul,ht.2,smul_zero,smul_zero]

end Board

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Reading (j : I) (t : V F₃) : Prop where
  regular : h.Regular j
  window : d.linear t ∈ h.window j
  ne : t ≠ 0

theorem reading (hj : h.Regular j) (hn : 2 ≤ (h.group j).ncard) :
    ∃ t, d.Reading j t := by
  have he := h.window_size hj.live
  rw [hj.width] at he
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show h.window j ≠ ⊥ by
    intro ht
    rw [ht,finrank_bot] at he
    omega)
  refine ⟨d.coeff x,hj,by rwa [d.linear_coeff],?_⟩
  intro ht
  have hh := d.linear_coeff x
  rw [ht,d.linear_zero] at hh
  exact hx' hh.symm

theorem reading_off (hp : d.pivot i z 0) (hn : j ∉ h.group i) (ht : d.Reading j t) :
    h.x j ᵥ* h.tile z (d.linear t) (d.q 0) = 0 :=
  h.window_against hp ⟨ht.regular.live.1,hn⟩ ht.window

theorem response_top (x w t : V F₃) :
    x ᵥ* h.tile w (d.linear t) (d.q 0) =
      t 0 • d.values w 0 • x + t 1 • (x ᵥ* d.S w) + t 2 • (x ᵥ* d.H w) := by
  rw [d.tile_linear,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul,←d.row_diag]

theorem response_bottom (x w t : V F₃) :
    x ᵥ* h.tile w (d.linear t) (d.q 1) =
      t 0 • (x ᵥ* d.P w) + t 1 • d.values w 1 • x +
        t 2 • (-(d.values w 2 • x) - x ᵥ* d.H w) := by
  rw [d.tile_linear,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul,←d.row_diag]
  change _ + t 2 • (x ᵥ* d.M₀ w 2 1) = _
  rw [d.third_row,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one]

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Duo

variable {d : Frame h} (p : d.Duo i z r v)
include p

theorem response (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0) :
    t 0 • x + t 1 • (x ᵥ* d.P z) + t 2 • (x ᵥ* d.H z) = 0 := by
  rwa [d.response_top,p.first,one_smul,p.S_eq] at ht

theorem col_C (x : V F₃) : (x ᵥ* d.P z) ⬝ᵥ v = x ⬝ᵥ v := by
  rw [p.row_C,sub_dotProduct,neg_dotProduct,smul_dotProduct,p.rv,smul_eq_mul,mul_one]
  exact (show ∀ a : F₃, -a - a = a from by decide) _

theorem response_v (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0)
    (hx : x ⬝ᵥ v ≠ 0) : t 1 = -t 0 := by
  have he := congrArg (· ⬝ᵥ v) (p.response ht)
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    p.col_C,p.inside.mp (p.B_inside _),smul_zero,add_zero,←add_smul,zero_dotProduct] at he
  exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp he).resolve_right hx)

theorem response_minus (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0) (hx : x ⬝ᵥ v ≠ 0) :
    t 0 • (x ᵥ* ((1 : M F₃) - d.P z)) + t 2 • (x ᵥ* d.H z) = 0 := by
  rw [vecMul_sub,vecMul_one,smul_sub]
  have he := p.response ht
  rwa [p.response_v ht hx,neg_smul,←sub_eq_add_neg] at he

theorem ordinary_quad (hj : h.Regular j) (hn : j ∉ h.group i)
    (hl : 2 ≤ (h.group j).ncard) (hx : h.x j ⬝ᵥ v ≠ 0) :
    Row.quad (1 - d.P z) (d.H z) (h.x j) = 0 := by
  obtain ⟨t,ht⟩ := d.reading hj hl
  have he := d.reading_off p.pivot hn ht
  apply Row.wedge_relation _ (p.response_minus he hx)
  by_contra! hne
  have hh := p.response_v he hx
  rw [hne.1,neg_zero] at hh
  apply ht.ne
  ext m
  fin_cases m
  · exact hne.1
  · exact hh
  exact hne.2

theorem center_line (hx : h.x i ⬝ᵥ v = 0) :
    h.x i ᵥ* d.H z ∉ F₃ ∙ h.x i := by
  intro hn
  apply h.response_line p.pivot
  intro u
  rw [←d.linear_coeff u,d.response_top,p.S_eq,p.first,one_smul,Row.neg.mp (p.inside.mpr hx)]
  have he : h.x i ∈ F₃ ∙ h.x i := mem_span_singleton_self _
  exact add_mem (add_mem (smul_mem _ _ he) (smul_mem _ _ (neg_mem he))) (smul_mem _ _ hn)

theorem center_quad (hx : h.x i ⬝ᵥ v = 0) :
    Row.quad (1 - d.P z) (d.H z) (h.x i) ≠ 0 := by
  intro hn
  have ht : h.x i - -(h.x i) = -(h.x i) := by
    rw [sub_neg_eq_add,←neg_one_smul F₃,show (-1 : F₃) = 1 + 1 from by decide,add_smul,one_smul]
  rw [Row.quad,vecMul_sub,vecMul_one,Row.neg.mp (p.inside.mpr hx),ht,
    Row.wedge_iff (neg_ne_zero.mpr (h.x_ne p.live.1))] at hn
  apply p.center_line hx
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hn
  exact mem_span_singleton.mpr ⟨-a,by rw [neg_smul,←smul_neg,ha]⟩

theorem otherwise (hx : h.x i ⬝ᵥ v = 0) (hj : j ∈ h.light) (hn : j ∉ h.group i) :
    h.x j ⬝ᵥ v ≠ 0 := by
  intro hy
  obtain ⟨k,hk,hz⟩ := d.pair_dark p.pair
  exact h.light_away p.live hj hn (p.inside.mpr hx) (p.inside.mpr hy) p.inside_dim.le hk hz

theorem even_off (ht : h.Even i j k l) : h.x i ⬝ᵥ v ≠ 0 := by
  intro hx
  have hd := ht.trio.diff
  apply p.center_quad hx
  apply h.quad_complete hd
  · exact p.ordinary_quad ht.trio.first hd.ba ht.a.ge (p.otherwise hx hd.b hd.ba)
  · exact p.ordinary_quad ht.trio.second hd.ca ht.b.ge (p.otherwise hx hd.c hd.ca)
  exact p.ordinary_quad ht.trio.third hd.da ht.c.ge (p.otherwise hx hd.d hd.da)

theorem mixed (ht : h.Even i j k l ∨ h.Uneven i j k l) (a : F₃) :
    h.x i ∉ Row.eig (d.P z) a := by
  rcases ht with he|hu
  · intro hn
    rcases Row.sign p.square (h.x_ne p.live.1) (Row.mem.mp hn) with h₀|h₀
    · exact p.no_positive p.heavy (h₀ ▸ hn)
    exact p.even_off he (p.inside.mp (h₀ ▸ hn))
  exact d.pair_mixed p.pair (h.uneven_heavy hu) hu.trio.diff.ba a

theorem unique_axis (hj : j ∈ h.light) (hk : k ∈ h.light) (hn : k ∉ h.group j)
    (hx : h.x j ⬝ᵥ v = 0) : h.x k ⬝ᵥ v ≠ 0 := by
  intro hy
  obtain ⟨l,hl,hz⟩ := d.pair_dark p.pair
  exact h.light_away hj hk hn (p.inside.mpr hx) (p.inside.mpr hy) p.inside_dim.le hl hz

theorem triple_inside (ht : h.Uneven i j k l) : h.x j ⬝ᵥ v = 0 := by
  have hj := h.uneven_heavy ht
  obtain ⟨a,ha⟩ := d.pair_other p.pair hj ht.trio.diff.ba
  rcases Row.sign p.square (h.x_ne hj.live.1) (Row.mem.mp ha) with h₀|h₀
  · exact (p.no_positive hj (h₀ ▸ ha)).elim
  exact p.inside.mp (h₀ ▸ ha)

theorem ordinary_outside (ht : h.Even i j k l ∨ h.Uneven i j k l) :
    ∃ o₀ t, o₀ ∉ h.group i ∧ d.Reading o₀ t ∧ h.x o₀ ⬝ᵥ v ≠ 0 := by
  rcases ht with he|hu
  · have hd := he.trio.diff
    by_cases hj : h.x j ⬝ᵥ v = 0
    · obtain ⟨t,ht⟩ := d.reading he.trio.second he.b.ge
      exact ⟨k,t,hd.ca,ht,p.unique_axis hd.b hd.c hd.cb hj⟩
    obtain ⟨t,ht⟩ := d.reading he.trio.first he.a.ge
    exact ⟨j,t,hd.ba,ht,hj⟩
  have hd := hu.trio.diff
  obtain ⟨t,ht⟩ := d.reading hu.trio.second hu.pair.ge
  exact ⟨k,t,hd.ca,ht,p.unique_axis hd.b hd.c hd.cb (p.triple_inside hu)⟩

theorem live_off (ht : h.Even i j k l ∨ h.Uneven i j k l) : h.x i ⬝ᵥ v ≠ 0 :=
  fun hx => p.mixed ht (-1) (p.inside.mpr hx)

theorem top_v (ht : t 1 = -t 0) (x w : V F₃) :
    (x ᵥ* h.tile w (d.linear t) (d.q 0)) ⬝ᵥ v =
      (t 0 * (d.values w 0 - r ⬝ᵥ d.S w *ᵥ v) + t 2 * (r ⬝ᵥ d.H w *ᵥ v)) * (x ⬝ᵥ v) := by
  rw [d.response_top,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,p.S_test,p.H_test,ht,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem bottom_v (ht : t 1 = -t 0) (x w : V F₃) :
    (x ᵥ* h.tile w (d.linear t) (d.q 1)) ⬝ᵥ v =
      (t 0 * (r ⬝ᵥ d.P w *ᵥ v - d.values w 1) -
        t 2 * (d.values w 2 + r ⬝ᵥ d.H w *ᵥ v)) * (x ⬝ᵥ v) := by
  rw [d.response_bottom,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,sub_dotProduct,neg_dotProduct,smul_dotProduct,
    p.P_test,p.H_test,ht,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem dark_sign (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0) :
    d.coeffs j 1 = -d.coeffs j 0 :=
  p.response_v (d.dark_zero hj z (d.q 0)) hn

theorem dark_first (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0) : d.coeffs j 0 ≠ 0 :=
  d.pair_lead p.pair hj (fun hx => hn (p.inside.mp hx))

theorem slope_mul (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0) :
    d.coeffs j 0 * d.slope j = d.coeffs j 2 := by
  rw [slope,←mul_assoc,mul_inv_cancel₀ (p.dark_first hj hn),one_mul]

theorem slope_S (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0) (w : V F₃) :
    r ⬝ᵥ d.S w *ᵥ v = d.values w 0 + d.slope j * (r ⬝ᵥ d.H w *ᵥ v) := by
  have he := p.top_v (p.dark_sign hj hn) (h.x j) w
  rw [d.dark_zero hj,zero_dotProduct] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_right hn
  apply mul_left_cancel₀ (p.dark_first hj hn)
  rw [mul_add,←mul_assoc,p.slope_mul hj hn]
  linear_combination -ht

theorem slope_P (hj : j ∈ h.dark) (hn : h.x j ⬝ᵥ v ≠ 0) (w : V F₃) :
    r ⬝ᵥ d.P w *ᵥ v = d.values w 1 + d.slope j * (d.values w 2 + r ⬝ᵥ d.H w *ᵥ v) := by
  have he := p.bottom_v (p.dark_sign hj hn) (h.x j) w
  rw [d.dark_zero hj,zero_dotProduct] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_right hn
  apply mul_left_cancel₀ (p.dark_first hj hn)
  rw [mul_add,←mul_assoc,p.slope_mul hj hn]
  linear_combination ht

theorem graph_first (ht : d.Graph i z y w x) :
    (r ⬝ᵥ d.P w *ᵥ v - d.values w 0) * (h.x i ⬝ᵥ v) =
      (y ⬝ᵥ d.r 0) * (x ⬝ᵥ v) := by
  have he := congrArg (· ⬝ᵥ v) ht.first
  rwa [sub_dotProduct,p.P_test,smul_dotProduct,p.col_C,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,←sub_mul] at he

theorem graph_second (ht : d.Graph i z y w x) :
    (d.values w 1 - r ⬝ᵥ d.S w *ᵥ v) * (h.x i ⬝ᵥ v) =
      (y ⬝ᵥ d.r 1) * (x ⬝ᵥ v) := by
  have he := congrArg (· ⬝ᵥ v) ht.second
  rwa [sub_dotProduct,p.col_C,p.S_test,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,←sub_mul] at he

theorem graph_third (hy : y ⬝ᵥ d.r 2 = 1) (ht : d.Graph i z y w x) :
    x ⬝ᵥ v = (r ⬝ᵥ d.H w *ᵥ v - d.values w 2) * (h.x i ⬝ᵥ v) := by
  have he := congrArg (· ⬝ᵥ v) ht.third
  rw [hy,one_smul,sub_dotProduct,neg_dotProduct,smul_dotProduct,p.row_plus,
    neg_dotProduct,smul_dotProduct,p.rv,p.H_test,smul_eq_mul,smul_eq_mul,mul_one] at he
  rw [←he]
  ring

theorem levels (hi : h.x i ⬝ᵥ v ≠ 0) (he : h.Screen i y) (hy : y ⬝ᵥ d.r 2 = 1)
    (w : V F₃) :
    r ⬝ᵥ d.P w *ᵥ v - d.values w 0 =
      (y ⬝ᵥ d.r 0) * (r ⬝ᵥ d.H w *ᵥ v - d.values w 2) ∧
    d.values w 1 - r ⬝ᵥ d.S w *ᵥ v =
      (y ⬝ᵥ d.r 1) * (r ⬝ᵥ d.H w *ᵥ v - d.values w 2) := by
  obtain ⟨x,hx⟩ := d.graph p.pivot he w
  constructor
  · apply mul_right_cancel₀ hi
    rw [p.graph_first hx,p.graph_third hy hx,mul_assoc]
  apply mul_right_cancel₀ hi
  rw [p.graph_second hx,p.graph_third hy hx,mul_assoc]

omit p [Fintype I] in
theorem field : ∀ a b h e : F₃, a ≠ 0 → b ≠ 0 →
    h * e - 1 = a * e → -(1 + h * e) = b * e → h = 0 ∧ e ≠ 0 := by decide

theorem slope_zero (ht : h.Even i j k l ∨ h.Uneven i j k l) (hj : o₀ ∈ h.dark)
    (hn : h.x o₀ ⬝ᵥ v ≠ 0) : d.slope o₀ = 0 ∧ r ⬝ᵥ d.H (d.coord 0) *ᵥ v ≠ 0 := by
  obtain ⟨y,he,hy⟩ := p.screen
  have ha := d.screen_first p.pair he (p.mixed ht)
  have hb := d.screen_second p.pair he (p.mixed ht)
  have hh := p.levels (p.live_off ht) he hy (d.coord 0)
  rw [p.slope_P hj hn,p.slope_S hj hn,d.val_same,
    d.val_off (show (0 : Axis) ≠ 1 by decide),d.val_off (show (0 : Axis) ≠ 2 by decide),
    zero_add,zero_add,sub_zero,zero_sub] at hh
  exact field _ _ _ _ ha hb hh.1 hh.2

theorem plain (ht : h.Even i j k l ∨ h.Uneven i j k l) (w : V F₃) :
    r ⬝ᵥ d.P w *ᵥ v = d.values w 1 ∧ r ⬝ᵥ d.S w *ᵥ v = d.values w 0 := by
  obtain ⟨o₀,hj,hn⟩ := p.dark_outside
  rw [p.slope_P hj hn,p.slope_S hj hn,(p.slope_zero ht hj hn).1,
    zero_mul,zero_mul,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem H_live (ht : h.Even i j k l ∨ h.Uneven i j k l) : r ⬝ᵥ d.H (d.coord 0) *ᵥ v ≠ 0 := by
  obtain ⟨o₀,hj,hn⟩ := p.dark_outside
  exact (p.slope_zero ht hj hn).2

theorem response_positive (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0)
    (hx : x ⬝ᵥ v ≠ 0) (hn : t ≠ 0) (he : t 2 = 0) : x ∈ Row.eig (d.P z) 1 := by
  have hh := p.response_minus ht hx
  have ha : t 0 ≠ 0 := by
    intro hy
    have hu := p.response_v ht hx
    rw [hy,neg_zero] at hu
    apply hn
    ext m
    fin_cases m
    · exact hy
    · exact hu
    exact he
  rw [he,zero_smul,add_zero,vecMul_sub,vecMul_one] at hh
  exact Row.minus_zero.mp ((smul_eq_zero.mp hh).resolve_left ha)

theorem bright (ht : h.Even i j k l ∨ h.Uneven i j k l) :
    ∃ o₀ ∈ h.dark, h.x o₀ ∈ Row.eig (d.P z) 1 := by
  obtain ⟨o₀,hj,hn⟩ := p.dark_outside
  have he := p.slope_mul hj hn
  rw [(p.slope_zero ht hj hn).1,mul_zero] at he
  refine ⟨o₀,hj,p.response_positive (d.dark_zero hj z (d.q 0)) hn ?_ he.symm⟩
  intro hh
  exact p.dark_first hj hn (congrFun hh 0)

theorem no_light (ht : h.Even i j k l ∨ h.Uneven i j k l) (hj : o₀ ∈ h.light) :
    h.x o₀ ∉ Row.eig (d.P z) 1 := by
  obtain ⟨i₁,ha,he⟩ := p.bright ht
  intro hs
  have hh := line_of_mem hs (h.x_ne hj.1) p.low_dim
  exact (h.light_apart hj ha).2 (hh.le he)

theorem row_upper (ht : h.Even i j k l ∨ h.Uneven i j k l)
    (hu : d.Reading o₀ t) (hn : o₀ ∉ h.group i) (hx : h.x o₀ ⬝ᵥ v ≠ 0) (w : V F₃) :
    (h.x o₀ ᵥ* h.tile w (d.linear t) (d.q 0)) ⬝ᵥ v =
      (t 2 * (r ⬝ᵥ d.H w *ᵥ v)) * (h.x o₀ ⬝ᵥ v) := by
  have he := p.response_v (d.reading_off p.pivot hn hu) hx
  rw [p.top_v he,(p.plain ht w).2,sub_self,mul_zero,zero_add]

theorem row_pair (ht : h.Even i j k l ∨ h.Uneven i j k l)
    (hu : d.Reading o₀ t) (hn : o₀ ∉ h.group i) (hx : h.x o₀ ⬝ᵥ v ≠ 0) (w : V F₃) :
    (h.x o₀ ᵥ* h.tile w (d.linear t) (d.q 0)) ⬝ᵥ v +
      (h.x o₀ ᵥ* h.tile w (d.linear t) (d.q 1)) ⬝ᵥ v =
      -(t 2 * d.values w 2) * (h.x o₀ ⬝ᵥ v) := by
  have he := p.response_v (d.reading_off p.pivot hn hu) hx
  rw [p.row_upper ht hu hn hx,p.bottom_v he,(p.plain ht w).1]
  ring

theorem row_seed (ht : h.Even i j k l ∨ h.Uneven i j k l)
    (hu : d.Reading o₀ t) (hn : o₀ ∉ h.group i) (hx : h.x o₀ ⬝ᵥ v ≠ 0)
    (ha : t 2 ≠ 0) : h.weight (d.coord 0) o₀ ≠ 0 := by
  intro hw
  have he := p.row_upper ht hu hn hx (d.coord 0)
  rw [h.regular_tile hu.regular hu.window hw,zero_dotProduct] at he
  exact mul_ne_zero (mul_ne_zero ha (p.H_live ht)) hx he.symm

theorem row_stop (ht : h.Even i j k l ∨ h.Uneven i j k l)
    (hu : d.Reading o₀ t) (hn : o₀ ∉ h.group i) (hx : h.x o₀ ⬝ᵥ v ≠ 0) : t 2 = 0 := by
  by_contra ha
  have hw := p.row_seed ht hu hn hx ha
  have he := p.row_pair ht hu hn hx (d.coord 2)
  have hh := p.row_pair ht hu hn hx (d.coord 0)
  rw [d.val_off (show (0 : Axis) ≠ 2 by decide),mul_zero,neg_zero,zero_mul] at hh
  rw [d.val_same,mul_one,h.regular_scale hu.regular hu.window hw (d.coord 2) (d.q 0),
    h.regular_scale hu.regular hu.window hw (d.coord 2) (d.q 1),smul_dotProduct,
    smul_dotProduct,←smul_add,hh,smul_zero] at he
  exact mul_ne_zero (neg_ne_zero.mpr ha) hx he.symm

theorem impossible (ht : h.Even i j k l ∨ h.Uneven i j k l) : False := by
  obtain ⟨o₀,t,hn,hu,hx⟩ := p.ordinary_outside ht
  exact p.no_light ht hu.regular.live (p.response_positive (d.reading_off p.pivot hn hu)
    hx hu.ne (p.row_stop ht hu hn hx))

end Duo

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem pair_rank_stop (hp : d.PairCase i z) (hr : 2 ≤ (d.H z).rank)
    (ht : h.Even i j k l ∨ h.Uneven i j k l) : False := by
  obtain ⟨e,r,v,p⟩ := d.duo hp hr
  exact p.impossible ht

theorem pair_uneven (hp : d.PairCase i z) (ht : h.Uneven i j k l) : False :=
  d.pair_rank_stop hp (d.pair_uneven_rank hp ht) (Or.inr ht)

include d in
theorem uneven (ht : h.Uneven i j k l) : False := by
  rcases d.entry_cases ht.trio.center with ⟨e,z,he⟩|⟨e,he⟩
  · exact e.pair_uneven he ht
  exact e.solo_uneven he ht

end Frame

namespace Row

section

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Three (f g h x y z u v w : V F₃) : Prop where
  fg : Apart F₃ f g
  fh : Apart F₃ f h
  gh : Apart F₃ g h
  large : ∃ t, 2 ≤ ((f ⬝ᵥ t) • dy x u + (g ⬝ᵥ t) • dy y v + (h ⬝ᵥ t) • dy z w).rank
  ray : ∀ t, ((f ⬝ᵥ t) • dy x u + (g ⬝ᵥ t) • dy y v + (h ⬝ᵥ t) • dy z w).rank ≤ 1 →
    (f ⬝ᵥ t) • dy x u + (g ⬝ᵥ t) • dy y v + (h ⬝ᵥ t) • dy z w = 0

theorem large_smul (h : 2 ≤ X.rank) (hn : (α • X).rank ≤ 1) : α • X = 0 := by
  by_cases ha : α = 0
  · rw [ha,zero_smul]
  have he : rPart X ≤ rPart (α • X) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨α⁻¹ • x,by rw [vecMulLinear_apply,vecMulLinear_apply,smul_vecMul,
      vecMul_smul,inv_smul_smul₀ ha]⟩
  have ht := finrank_mono he
  rw [rPart_dim,rPart_dim] at ht
  omega

end

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃} {h : V F₃}

namespace Three

variable (p : Three f g h x y z u v w)
include p

theorem left : Three g f h y x z v u w := by
  refine ⟨p.fg.symm,p.gh,p.fh,?_,?_⟩
  · obtain ⟨t,ht⟩ := p.large
    exact ⟨t,by rwa [add_comm (_ • _) (_ • _)]⟩
  intro t
  rw [add_comm (_ • _) (_ • _)]
  exact p.ray t

theorem right : Three f h g x z y u w v := by
  refine ⟨p.fh,p.fg,p.gh.symm,?_,?_⟩
  · obtain ⟨t,ht⟩ := p.large
    exact ⟨t,by rwa [add_right_comm]⟩
  intro t
  rw [add_right_comm]
  exact p.ray t

theorem transpose : Three f g h u v w x y z := by
  refine ⟨p.fg,p.fh,p.gh,?_,?_⟩
  · obtain ⟨t,ht⟩ := p.large
    refine ⟨t,?_⟩
    rwa [←Matrix.rank_transpose,transpose_add,transpose_add,transpose_smul,transpose_smul,
      transpose_smul,dy,dy,dy,transpose_vecMulVec,transpose_vecMulVec,transpose_vecMulVec]
  intro t ht
  have he := p.ray t
  rw [←Matrix.rank_transpose,transpose_add,transpose_add,transpose_smul,transpose_smul,
    transpose_smul,dy,dy,dy,transpose_vecMulVec,transpose_vecMulVec,transpose_vecMulVec] at ht
  have hh := congrArg Matrix.transpose (he ht)
  rwa [transpose_add,transpose_add,transpose_smul,transpose_smul,
    transpose_smul,dy,dy,dy,transpose_vecMulVec,transpose_vecMulVec,transpose_vecMulVec,
    transpose_zero] at hh

theorem first_ne : dy x u ≠ 0 := by
  intro hn
  obtain ⟨a,b,ha,hb,hc,hd⟩ := dual_two p.gh
  have hy := p.ray a
  rw [hn,smul_zero,ha,hb,one_smul,zero_smul,zero_add,add_zero] at hy
  have hz := p.ray b
  rw [hn,smul_zero,hc,hd,one_smul,zero_smul,zero_add,zero_add] at hz
  obtain ⟨t,ht⟩ := p.large
  rw [hn,hy (Matrix.rank_vecMulVec_le _ _),hz (Matrix.rank_vecMulVec_le _ _),
    smul_zero,smul_zero,smul_zero,zero_add,zero_add,Matrix.rank_zero] at ht
  omega

theorem x_ne : x ≠ 0 := by
  intro hn
  apply p.first_ne
  rw [hn,dy,zero_vecMulVec]

theorem u_ne : u ≠ 0 := p.transpose.x_ne

theorem span (hy : y ∈ F₃ ∙ x) (hz : z ∈ F₃ ∙ x) : False := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hz
  obtain ⟨t,ht⟩ := p.large
  have he : 2 ≤ (dy x ((f ⬝ᵥ t) • u + (g ⬝ᵥ t) • a • v + (h ⬝ᵥ t) • b • w)).rank := by
    rwa [dy,vecMulVec_add,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,vecMulVec_smul,
      vecMulVec_smul,vecMulVec_smul,←smul_vecMulVec a,←smul_vecMulVec b]
  exact (by decide : ¬2 ≤ (1 : ℕ)) (he.trans (Matrix.rank_vecMulVec_le _ _))

theorem pair_scale (ht : ∀ t, (f ⬝ᵥ t) • α • x + (g ⬝ᵥ t) • β • y + (h ⬝ᵥ t) • γ • z = 0)
    (ha : α ≠ 0) : y ∈ F₃ ∙ x := by
  obtain ⟨t,_,hf,hh,_⟩ := dual_two p.fh
  have he := ht t
  rw [hf,hh,one_smul,zero_smul,add_zero,smul_smul] at he
  have hn : (g ⬝ᵥ t) * β ≠ 0 := by
    intro hy
    rw [hy,zero_smul,add_zero] at he
    exact smul_ne_zero ha p.x_ne he
  apply mem_span_singleton.mpr
  refine ⟨((g ⬝ᵥ t) * β)⁻¹ * -α,?_⟩
  rw [←smul_smul,neg_smul,←eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ hn]

theorem free_first (ht : ∀ t, (f ⬝ᵥ t) • α • x + (g ⬝ᵥ t) • β • y + (h ⬝ᵥ t) • γ • z = 0) :
    α = 0 := by
  by_contra ha
  have he : ∀ t, (f ⬝ᵥ t) • α • x + (h ⬝ᵥ t) • γ • z + (g ⬝ᵥ t) • β • y = 0 := by
    intro t
    rw [add_right_comm,ht]
  exact p.span (p.pair_scale ht ha) (p.right.pair_scale he ha)

theorem free (ht : ∀ t, (f ⬝ᵥ t) • α • x + (g ⬝ᵥ t) • β • y + (h ⬝ᵥ t) • γ • z = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  refine ⟨p.free_first ht,p.left.free_first (α:=β) (β:=α) (γ:=γ) ?_,
    p.right.left.free_first (α:=γ) (β:=α) (γ:=β) ?_⟩
  · intro t
    rw [add_comm (_ • _) (_ • _),ht]
  intro t
  rw [add_comm (_ • _) (_ • _),add_right_comm,ht]

end Three

end Row

namespace Frame

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {a b c : Axis → V F₃} {J : M F₃} {o₀ i₀ i₁ i₂ : I}

namespace Expansion

variable {d : Frame h} (p : d.Expansion i j k l z X Y Z a b c)
include p

theorem left : d.Expansion i k j l z Y X Z b a c := d.expansion_left p
theorem right : d.Expansion i j l k z X Z Y a c b := d.expansion_right p

theorem projected (J : M F₃) (w : V F₃) (m n : Axis) :
    J * d.residue z w m n =
      h.weight w j • dy (J *ᵥ d.project z m X) (a n) +
      h.weight w k • dy (J *ᵥ d.project z m Y) (b n) +
      h.weight w l • dy (J *ᵥ d.project z m Z) (c n) := by
  simp only [p.eq,mul_add,Matrix.mul_smul,dy,mul_vecMulVec]

theorem three (hj : 2 ≤ J.rank) (ha : J * d.S z = 0) :
    Row.Three (h.w j) (h.w k) (h.w l)
      (J *ᵥ d.project z 1 X) (J *ᵥ d.project z 1 Y) (J *ᵥ d.project z 1 Z)
      (a 1) (b 1) (c 1) := by
  have he : ∀ w, d.values w 1 • J =
      (h.w j ⬝ᵥ w) • dy (J *ᵥ d.project z 1 X) (a 1) +
      (h.w k ⬝ᵥ w) • dy (J *ᵥ d.project z 1 Y) (b 1) +
      (h.w l ⬝ᵥ w) • dy (J *ᵥ d.project z 1 Z) (c 1) := by
    intro w
    have hh := p.projected J w 1 1
    rwa [d.left_bottom,mul_sub,Matrix.mul_smul,mul_one,←mul_assoc,ha,zero_mul,sub_zero] at hh
  exact ⟨h.trio_apart p.right.left.even.trio,h.trio_apart p.left.even.trio,
    h.trio_apart p.even.trio,⟨d.coord 1,by rwa [←he,d.val_same,one_smul]⟩,
    fun w => by rw [←he];exact Row.large_smul hj⟩

theorem left_free (hj : 2 ≤ J.rank) (ha : J * d.S z = 0)
    (ht : ∀ w, (J * d.residue z w 1 n) *ᵥ u = 0) :
    a n ⬝ᵥ u = 0 ∧ b n ⬝ᵥ u = 0 ∧ c n ⬝ᵥ u = 0 := by
  apply (p.three hj ha).free
  intro w
  have he := ht w
  rwa [p.projected,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    dy_project,dy_project,dy_project] at he

theorem block_free (hj : 2 ≤ J.rank) (ha : J * d.S z = 0)
    (ht : ∀ w, (J * d.residue z w 1 n) *ᵥ u = 0) (w : V F₃) (m : Axis) :
    d.residue z w m n *ᵥ u = 0 := by
  obtain ⟨he,hf,hg⟩ := p.left_free hj ha ht
  rw [p.eq,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    dy_project,dy_project,dy_project,he,hf,hg,zero_smul,zero_smul,zero_smul,
    smul_zero,smul_zero,smul_zero,zero_add,zero_add]

theorem bottom_free (hj : 2 ≤ J.rank) (ha : J * d.S z = 0)
    (ht : ∀ w, h.weight w j • α • a 1 + h.weight w k • β • b 1 +
      h.weight w l • γ • c 1 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 :=
  (p.three hj ha).transpose.free ht

end Expansion

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃} {J : M F₃}

theorem projected_rank (u r : V F₃) : 2 ≤ ((1 : M F₃) - dy u r).rank := by
  have he := origin (-dy u r)
  rw [neg_rank,←sub_eq_add_neg] at he
  have hh : (dy u r).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  omega

theorem project_exists (hu : u ≠ 0) : ∃ J : M F₃, 2 ≤ J.rank ∧ J *ᵥ u = 0 := by
  obtain ⟨r,hr⟩ := dual_vector hu
  exact ⟨_,projected_rank u r,by rw [sub_mulVec,one_mulVec,dy_project,
    dotProduct_comm,hr,one_smul,sub_self]⟩

theorem project_comm (hu : J *ᵥ u = 0) (hr : r ≠ 0) (hc : X * dy u r = dy u r * X) :
    (J * X) *ᵥ u = 0 := by
  have he := congrArg (J * ·) hc
  rw [←mul_assoc,←mul_assoc,dy,mul_vecMulVec,mul_vecMulVec,hu,zero_vecMulVec,zero_mul] at he
  by_contra hn
  exact dy_ne hn hr he

end Row

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {a b c : Axis → V F₃} {J : M F₃} {o₀ i₀ i₁ i₂ : I}

namespace Expansion

variable {d : Frame h} (p : d.Expansion i j k l z X Y Z a b c)
include p

theorem col_top (hj : 2 ≤ J.rank) (hu : J *ᵥ u = 0)
    (hr : r ≠ 0) (hs : d.S z = dy u r) (w : V F₃) (m : Axis) :
    d.residue z w m 0 *ᵥ u = 0 := by
  have ha : J * d.S z = 0 := by rw [hs,dy,mul_vecMulVec,hu,zero_vecMulVec]
  apply p.block_free hj ha _ w m
  intro t
  have hc : d.S t * d.S z = d.S z * d.S t := d.commute _ _ _ _ _
  rw [hs] at hc
  rw [d.left_top,mul_sub,Matrix.mul_smul,ha,smul_zero,sub_zero,Row.project_comm hu hr hc]

theorem col_bottom (hj : 2 ≤ J.rank) (hu : J *ᵥ u = 0)
    (hs : d.S z = dy u r) (w : V F₃) (m : Axis) :
    d.residue z w m 1 *ᵥ u = 0 := by
  have ha : J * d.S z = 0 := by rw [hs,dy,mul_vecMulVec,hu,zero_vecMulVec]
  apply p.block_free hj ha _ w m
  intro t
  rw [d.left_bottom,mul_sub,Matrix.mul_smul,mul_one,←mul_assoc,ha,zero_mul,sub_zero,
    smul_mulVec,hu,smul_zero]

end Expansion

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Thin (i : I) (z u r : V F₃) : Prop where
  pivot : d.pivot i z 0
  u_ne : u ≠ 0
  r_ne : r ≠ 0
  S_eq : d.S z = dy u r
  top : ∀ w m, d.residue z w m 0 *ᵥ u = 0
  bottom : ∀ w m, d.residue z w m 1 *ᵥ u = 0

theorem thin_of (hp : d.pivot i z 0) (ht : h.Even i j k l)
    (hu : u ≠ 0) (hr : r ≠ 0) (hs : d.S z = dy u r) : d.Thin i z u r := by
  obtain ⟨X,Y,Z,a,b,c,p⟩ := d.expansion hp ht
  obtain ⟨J,hj,he⟩ := Row.project_exists hu
  exact ⟨hp,hu,hr,hs,p.col_top hj he hr hs,p.col_bottom hj he hs⟩

theorem thin (hp : d.pivot i z 0) (ht : h.Even i j k l) (hr : (d.S z).rank = 1) :
    ∃ u r, d.Thin i z u r := by
  obtain ⟨r,u,hr,hu,_,hs⟩ := Row.decompose hr
  exact ⟨u,r,d.thin_of hp ht hu hr hs⟩

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Thin

variable {d : Frame h} (p : d.Thin i z u r)
include p

theorem left (w : V F₃) : r ⬝ᵥ d.P w *ᵥ u = d.values w 1 := by
  have he := p.bottom w 1
  rw [d.left_bottom,sub_mulVec,smul_mulVec,one_mulVec,←mulVec_mulVec,p.S_eq,
    dy_project,sub_eq_zero] at he
  exact smul_left_injective F₃ p.u_ne he.symm

theorem top_u (w : V F₃) : d.H w *ᵥ u = d.values w 0 • d.H z *ᵥ u := by
  have he := p.top w 2
  rwa [d.right_top,sub_mulVec,smul_mulVec,sub_eq_zero] at he

theorem right (w : V F₃) : d.H z *ᵥ d.P w *ᵥ u =
    -(d.values w 2 • u) - d.values w 0 • d.H z *ᵥ u := by
  have he := p.bottom w 2
  rw [d.right_bottom,sub_mulVec,sub_mulVec,neg_mulVec,smul_mulVec,one_mulVec,
    ←mulVec_mulVec,p.top_u,sub_eq_zero] at he
  exact he.symm

theorem right_one : d.H z *ᵥ d.P (d.coord 1) *ᵥ u = 0 := by
  rw [p.right,d.val_off (show (1 : Axis) ≠ 2 by decide),d.val_off
    (show (1 : Axis) ≠ 0 by decide),zero_smul,zero_smul,neg_zero,sub_zero]

theorem right_two : d.H z *ᵥ d.P (d.coord 2) *ᵥ u = -u := by
  rw [p.right,d.val_same,d.val_off (show (2 : Axis) ≠ 0 by decide),
    one_smul,zero_smul,sub_zero]

theorem pilot : r ⬝ᵥ d.P (d.coord 1) *ᵥ u = 1 := by rw [p.left,d.val_same]

theorem image : u ∈ cPart (d.H z) :=
  ⟨-(d.P (d.coord 2) *ᵥ u),by rw [mulVecLin_apply,mulVec_neg,p.right_two,neg_neg]⟩

theorem second_zero : d.values z 1 = 0 := by
  by_contra hn
  have he := Matrix.rank_mul_le_left (d.M₀ z 1 0) (d.M₀ z 0 1)
  rw [d.product p.pivot,Row.scalar_rank hn] at he
  have ht := he.trans (show (d.S z).rank ≤ 1 by rw [p.S_eq];exact Matrix.rank_vecMulVec_le _ _)
  omega

theorem third_zero : d.values z 2 = 0 := by
  by_contra hn
  have he := p.right_one
  change d.M₀ z 2 0 *ᵥ d.P (d.coord 1) *ᵥ u = 0 at he
  rw [d.col_scaled p.pivot hn,smul_mulVec] at he
  have hh := congrArg (d.M₀ z 0 2 *ᵥ ·) ((smul_eq_zero.mp he).resolve_left hn)
  rw [mulVec_mulVec,d.row_square p.pivot hn,one_mulVec,mulVec_zero] at hh
  have ht := p.pilot
  rw [hh,dotProduct_zero] at ht
  exact zero_ne_one ht

theorem axis : z = d.coord 0 := d.single_case p.pivot p.second_zero p.third_zero

theorem solo : d.Solo i := by rw [Solo,←p.axis];exact p.pivot.toSeed

end Thin

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem pair_even (hp : d.PairCase i z) (ht : h.Even i j k l) : False := by
  by_cases hr : 2 ≤ (d.H z).rank
  · exact d.pair_rank_stop hp hr (Or.inl ht)
  have he := Row.row_rank (show d.H z ≠ 0 from d.E_ne hp.pivot 2)
  rw [rPart_dim] at he
  have ht' : (d.swap12.S z).rank = 1 := show (d.H z).rank = 1 by omega
  obtain ⟨u,r,p⟩ := d.swap12.thin (show d.swap12.pivot i z 0 from hp.pivot) ht ht'
  exact hp.second p.third_zero

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Thin

variable {d : Frame h} (p : d.Thin i z u r)
include p

theorem row_block : r ∉ rPart (d.H z) := by
  rintro ⟨x,hx⟩
  have he := p.pilot
  rw [←hx,vecMulLinear_apply,←dotProduct_mulVec,p.right_one,dotProduct_zero] at he
  exact zero_ne_one he

theorem H_live (hx : x ⬝ᵥ u ≠ 0) : x ᵥ* d.H z ≠ 0 := by
  intro hn
  have ht := congrArg (· ⬝ᵥ d.P (d.coord 2) *ᵥ u) hn
  rw [←dotProduct_mulVec,p.right_two,dotProduct_neg,zero_dotProduct,neg_eq_zero] at ht
  exact hx ht

theorem H_null (hl : (d.H z).rank ≤ 1) (hx : x ⬝ᵥ u = 0) : x ᵥ* d.H z = 0 := by
  have he := line_of_mem p.image p.u_ne ((cPart_dim (d.H z)).le.trans hl)
  ext m
  have hh : d.H z *ᵥ Pi.single m 1 ∈ cPart (d.H z) := ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (he.le hh)
  have ht := congrArg (x ⬝ᵥ ·) ha
  rw [dotProduct_smul,hx,smul_zero,dotProduct_mulVec,dotProduct_single,mul_one] at ht
  exact ht.symm

theorem response (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0) :
    t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.H z) = 0 := by
  rwa [d.response_top,d.pivot_value p.pivot,one_smul,p.S_eq,dy,vecMul_vecMulVec,smul_smul] at ht

theorem response_lead (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0)
    (hx : x ∉ (F₃ ∙ r ⊔ rPart (d.H z) : Lines F₃)) : t 0 = 0 := by
  by_contra hn
  apply hx
  rw [←Submodule.smul_mem_iff _ hn]
  have he := p.response ht
  rw [add_assoc] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact neg_mem (Submodule.mem_sup.mpr ⟨_,mem_span_singleton.mpr ⟨_,rfl⟩,_,
    smul_mem _ _ ⟨x,rfl⟩,rfl⟩)

theorem response_both (ht : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0)
    (hn : t ≠ 0) (hh : x ⬝ᵥ u ≠ 0) : x ∈ (F₃ ∙ r ⊔ rPart (d.H z) : Lines F₃) := by
  by_contra hx
  have he := p.response ht
  have ha := p.response_lead ht hx
  rw [ha,zero_smul,zero_add] at he
  have hb : t 1 = 0 := by
    by_contra hu
    apply p.row_block
    rw [←Submodule.smul_mem_iff _ (mul_ne_zero hu hh),eq_neg_of_add_eq_zero_left he]
    exact neg_mem (smul_mem _ _ ⟨x,rfl⟩)
  rw [hb,zero_mul,zero_smul,zero_add] at he
  apply hn
  ext m
  fin_cases m
  · exact ha
  · exact hb
  exact (smul_eq_zero.mp he).resolve_right (p.H_live hh)

theorem either (hj : h.Regular j) (hn : j ∉ h.group i) (hl : 2 ≤ (h.group j).ncard) :
    h.x j ∈ normal (F₃ ∙ u) ∨ h.x j ∈ (F₃ ∙ r ⊔ rPart (d.H z) : Lines F₃) := by
  obtain ⟨t,ht⟩ := d.reading hj hl
  rw [dot_at_line,dotProduct_comm]
  exact or_iff_not_imp_left.mpr
    (p.response_both (d.reading_off p.pivot hn ht) ht.ne)

theorem primary (hl : (d.H z).rank ≤ 1) : h.x i ⬝ᵥ u ≠ 0 := by
  intro hn
  apply h.response_line p.pivot
  intro x
  rw [←d.linear_coeff x,d.response_top,p.S_eq,dy,vecMul_vecMulVec,hn,p.H_null hl hn,
    zero_smul,smul_zero,smul_zero,add_zero,add_zero]
  exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))

omit p in
theorem dark_primary (d : Frame h) : ∃ o₀ ∈ h.dark, d.coeffs o₀ 0 ≠ 0 := by
  obtain ⟨q,hq⟩ := h.has_plane
  obtain ⟨j,hj⟩ := h.dark_point hq
  obtain ⟨k,hk,_,ht⟩ := d.another hj 0
  exact ⟨k,hk,ht⟩

theorem union_dim (hl : (d.H z).rank ≤ 1) :
    finrank F₃ (F₃ ∙ r ⊔ rPart (d.H z) : Lines F₃) ≤ 2 := by
  have he := finrank_sup_add_finrank_inf_eq (F₃ ∙ r) (rPart (d.H z))
  rw [finrank_span_singleton p.r_ne,rPart_dim] at he
  omega

theorem both (hl : (d.H z).rank ≤ 1) (hj : j ∈ h.light) (hk : k ∈ h.light)
    (hn : k ∉ h.group j) :
    ¬ (h.x j ∈ normal (F₃ ∙ u) ∧ h.x k ∈ normal (F₃ ∙ u)) ∧
    ¬ (h.x j ∈ (F₃ ∙ r ⊔ rPart (d.H z) : Lines F₃) ∧
       h.x k ∈ (F₃ ∙ r ⊔ rPart (d.H z) : Lines F₃)) := by
  constructor
  · intro he
    have hh := plane_subset (h.sector_dim hj.1 ⟨hk.1,hn⟩).le (h.apart_other hj.1 ⟨hk.1,hn⟩)
      (h.sector_left j k) (h.sector_right j k) he.1 he.2
    have ht := hh (h.light_plane hj hk hn p.pivot.center.live)
    apply p.primary hl
    rwa [dotProduct_comm,←dot_at_line]
  intro he
  obtain ⟨o₀,ho,ha⟩ := dark_primary d
  exact ha (p.response_lead (d.dark_zero ho _ _)
    (h.light_away hj hk hn he.1 he.2 (p.union_dim hl) ho))

theorem rank (ht : h.Even i j k l) : 2 ≤ (d.H z).rank := by
  by_contra hn
  have hl := Nat.le_of_lt_succ (not_le.mp hn)
  have he := ht.trio.diff
  have hj := p.either ht.trio.first he.ba ht.a.ge
  have hk := p.either ht.trio.second he.ca ht.b.ge
  have hh := p.either ht.trio.third he.da ht.c.ge
  have ha := p.both hl he.b he.c he.cb
  have hb := p.both hl he.b he.d he.db
  have hc := p.both hl he.c he.d he.dc
  rcases hj with hj|hj
  · have hk' := hk.resolve_left (fun h => ha.1 ⟨hj,h⟩)
    have hh' := hh.resolve_left (fun h => hb.1 ⟨hj,h⟩)
    exact hc.2 ⟨hk',hh'⟩
  have hk' := hk.resolve_right (fun h => ha.2 ⟨hj,h⟩)
  have hh' := hh.resolve_right (fun h => hb.2 ⟨hj,h⟩)
  exact hc.1 ⟨hk',hh'⟩

theorem full (ht : h.Even i j k l) : d.Full i := by
  apply d.full_of p.solo
  rw [B₀,←p.axis]
  exact p.rank ht

end Thin

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem even_full (hi : d.Solo i) (ht : h.Even i j k l) :
    ∃ e : Frame h, e.Full i := by
  by_cases hn : 2 ≤ d.A₀.rank
  · exact ⟨_,d.shift_B hi hn⟩
  have he := Row.row_rank (d.solo_A hi)
  rw [rPart_dim] at he
  obtain ⟨u,r,p⟩ := d.thin (d.solo_pivot hi) ht (show d.A₀.rank = 1 by omega)
  exact ⟨d,p.full ht⟩

include d in
theorem even_normal (ht : h.Even i j k l) :
    ∃ (e : Frame h) (r v u g : V F₃), e.Normal i r v u g := by
  rcases d.entry_cases ht.trio.center with ⟨e,z,he⟩|⟨e,he⟩
  · exact (e.pair_even he ht).elim
  obtain ⟨f,hf⟩ := e.even_full he ht
  obtain ⟨a,r,v,u,g,p,_⟩ := f.standard hf
  exact ⟨a,r,v,u,g,p⟩

abbrev offset (z x t : V F₃) (X : M F₃) : F₃ :=
  t 1 * (x ⬝ᵥ d.project z 1 X) + t 2 * (x ⬝ᵥ d.project z 2 X)

abbrev residueRow (z x t w : V F₃) (n : Axis) :=
  t 1 • (x ᵥ* d.residue z w 1 n) + t 2 • (x ᵥ* d.residue z w 2 n)

theorem signal (x w t : V F₃) (n : Axis) :
    x ᵥ* h.tile w (d.linear t) (d.q n) =
      t 0 • (x ᵥ* d.M₀ w 0 n) + t 1 • (x ᵥ* d.M₀ w 1 n) + t 2 • (x ᵥ* d.M₀ w 2 n) := by
  rw [d.tile_linear,vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul]

theorem signal_zero (hp : d.pivot i z 0) (hh : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0) :
    t 0 • x + t 1 • (x ᵥ* d.M₀ z 1 0) + t 2 • (x ᵥ* d.M₀ z 2 0) = 0 := by
  rwa [d.signal,d.row_diag,d.pivot_value hp,one_smul] at hh

theorem signal_offset (hp : d.pivot i z 0) (hh : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0)
    (X : M F₃) :
    d.linear t ⬝ᵥ X *ᵥ x = d.offset z x t X := by
  have he := congrArg (· ⬝ᵥ d.r 0 ᵥ* X) (d.signal_zero hp hh)
  rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,zero_dotProduct] at he
  rw [d.linear_full,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,dotProduct_mulVec _ X,dotProduct_mulVec _ X,dotProduct_mulVec _ X,
    dotProduct_comm _ x,dotProduct_comm _ x,dotProduct_comm _ x,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,offset,project,project,dotProduct_sub,dotProduct_sub,
    dotProduct_mulVec x (d.M₀ z 1 0),dotProduct_mulVec x (d.M₀ z 2 0)]
  linear_combination he

theorem offset_group (hp : d.pivot i z 0) (hj : j ∈ h.group i) (x t : V F₃) :
    d.offset z x t (h.b j) = 0 := by
  rw [offset,d.project_zero hp (mem_hull _ hj),d.project_zero hp (mem_hull _ hj),
    dotProduct_zero,mul_zero,mul_zero,add_zero]

theorem offset_column (hp : d.pivot i z 0) (hc : h.Column i j X)
    (ht : d.offset z x t X = 0) (hk : k ∈ h.group j) :
    d.offset z x t (h.b k) = 0 := by
  obtain ⟨b,hb⟩ := d.project_factor hp hc
  rw [offset,hb k hk,hb k hk,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  unfold offset at ht
  linear_combination b k * ht

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {a b c : Axis → V F₃} {J : M F₃} {o₀ i₀ i₁ i₂ : I}

namespace Expansion

variable {d : Frame h} (p : d.Expansion i j k l z X Y Z a b c)
include p

theorem row (x t w : V F₃) (n : Axis) :
    d.residueRow z x t w n =
      h.weight w j • d.offset z x t X • a n + h.weight w k • d.offset z x t Y • b n +
        h.weight w l • d.offset z x t Z • c n := by
  ext m
  simp only [residueRow,p.eq,vecMul_add,vecMul_smul,dy,vecMul_vecMulVec,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,offset]
  ring

theorem offsets (hj : 2 ≤ J.rank) (ha : J * d.S z = 0)
    (ht : ∀ w, d.residueRow z x t w 1 = 0) :
    d.offset z x t X = 0 ∧ d.offset z x t Y = 0 ∧ d.offset z x t Z = 0 := by
  apply p.bottom_free hj ha
  intro w
  rw [←p.row,ht]

theorem annihilates (hj : 2 ≤ J.rank) (ha : J * d.S z = 0)
    (hh : x ᵥ* h.tile z (d.linear t) (d.q 0) = 0)
    (ht : ∀ w, d.residueRow z x t w 1 = 0) : h.annihilates x (d.linear t) := by
  obtain ⟨h₁,h₂,h₃⟩ := p.offsets hj ha ht
  intro m hm
  rw [d.signal_offset p.pivot hh]
  rw [h.trio_cover p.even.trio] at hm
  rcases hm with he|he|he|he
  · exact d.offset_group p.pivot he _ _
  · exact d.offset_column p.pivot p.first h₁ he
  · exact d.offset_column p.pivot p.second h₂ he
  exact d.offset_column p.pivot p.third h₃ he

end Expansion

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem linear_ne (ht : t ≠ 0) : d.linear t ≠ 0 := by
  intro hn
  apply ht
  ext m
  rw [←d.linear_dot t m,hn,zero_dotProduct]
  rfl

structure Balanced (i j k l : I) (r v u g : V F₃) : Prop extends d.Normal i r v u g where
  even : h.Even i j k l

include d in
theorem balanced (ht : h.Even i j k l) :
    ∃ (e : Frame h) (r v u g : V F₃), e.Balanced i j k l r v u g := by
  obtain ⟨e,r,v,u,g,p⟩ := d.even_normal ht
  exact ⟨e,r,v,u,g,p,ht⟩

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Balanced

variable {d : Frame h} (p : d.Balanced i j k l r v u g)
include p

theorem left : d.Balanced i k j l r v u g := ⟨p.toNormal,h.even_left p.even⟩
theorem right : d.Balanced i j l k r v u g := ⟨p.toNormal,h.even_right p.even⟩
theorem pivot : d.pivot i (d.coord 0) 0 := d.solo_pivot p.solo
theorem diff : h.Distinct i j k l := p.even.trio.diff
theorem heavy : h.Heavy i := h.heavy p.even.trio.center
theorem live : i ∈ h.light := p.diff.a
theorem active : j ∈ h.light := p.diff.b
theorem regular : h.Regular j := p.even.trio.first
theorem off : j ∉ h.group i := p.diff.ba
theorem read : ∃ t, d.Reading j t := d.reading p.regular p.even.a.ge

theorem thin : d.Thin i (d.coord 0) u r :=
  d.thin_of p.pivot p.even p.u_ne p.r_ne p.A

theorem large : 2 ≤ ((1 : M F₃) - d.A₀).rank := by rw [p.A];exact Row.projected_rank u r

theorem erase : (1 - d.A₀) * d.S (d.coord 0) = 0 := by
  change (1 - d.A₀) * d.A₀ = 0
  rw [p.A,dy,mul_vecMulVec,sub_mulVec,one_mulVec,←dy,dy_project,p.ru,one_smul,
    sub_self,dy,zero_vecMulVec]

theorem gu : g ⬝ᵥ u = 0 := by
  obtain ⟨x,hx⟩ := p.thin.image
  change d.B₀ *ᵥ x = u at hx
  rw [←hx,dotProduct_mulVec,p.gB,zero_dotProduct]

theorem expansion : ∃ X Y Z a b c, d.Expansion i j k l (d.coord 0) X Y Z a b c :=
  d.expansion p.pivot p.even

theorem P_scalar (w : V F₃) : r ⬝ᵥ d.P w *ᵥ v = d.values w 1 := by
  have he := p.thin.left w
  rw [dotProduct_mulVec,(p.P_eigen w).2,smul_dotProduct,p.ru,smul_eq_mul,mul_one] at he
  exact he

theorem rP (w : V F₃) : r ᵥ* d.P w = d.values w 1 • r := by
  rw [(p.P_eigen w).2,p.P_scalar]

theorem AP (w : V F₃) : d.A₀ * d.P w = d.values w 1 • d.A₀ := by
  rw [p.A,dy,vecMulVec_mul,p.rP,vecMulVec_smul]

theorem left_bottom (w : V F₃) :
    d.residue (d.coord 0) w 1 1 = d.values w 1 • (1 - d.A₀) := by
  rw [d.left_bottom,←A₀,p.AP,smul_sub]

theorem r_left (w : V F₃) : r ᵥ* d.residue (d.coord 0) w 1 1 = 0 := by
  rw [p.left_bottom,vecMul_smul,vecMul_sub,vecMul_one,p.row_A,p.ru,one_smul,sub_self,smul_zero]

theorem g_left (w : V F₃) : g ᵥ* d.residue (d.coord 0) w 1 1 = d.values w 1 • g := by
  rw [p.left_bottom,vecMul_smul,vecMul_sub,vecMul_one,p.row_A,p.gu,zero_smul,sub_zero]

theorem g_right (w : V F₃) : g ᵥ* d.residue (d.coord 0) w 2 1 =
    -(d.values w 2 + g ⬝ᵥ d.H w *ᵥ v) • g := by
  rw [d.right_bottom,vecMul_sub,vecMul_sub,vecMul_neg,vecMul_smul,vecMul_one,
    ←vecMul_vecMul,←B₀,p.gB,zero_vecMul,sub_zero,(p.H_eigen w).2,neg_smul,add_smul,
    neg_add,sub_eq_add_neg]

end Balanced

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure DarkProduct (x t : V F₃) : Prop where
  zero : h.annihilates x (d.linear t)
  row : x ≠ 0
  col : t ≠ 0

theorem DarkProduct.witness {d : Frame h} (hx : d.DarkProduct x t) :
    ∃ i ∈ h.dark, x ∈ F₃ ∙ h.x i ∧ t ∈ F₃ ∙ d.coeffs i := by
  obtain ⟨i,hi,he,hf⟩ := d.annihilator hx.zero hx.row (d.linear_ne hx.col)
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hf
  refine ⟨i,hi,he,mem_span_singleton.mpr ⟨a,?_⟩⟩
  have hh := congrArg d.coeff ha
  rw [←d.leg_linear,←d.linear_smul,d.coeff_linear,d.coeff_linear] at hh
  exact hh

theorem DarkProduct.off {d : Frame h} (hx : d.DarkProduct x t) (hq : h.Separated q) :
    x ⬝ᵥ q ≠ 0 := by
  obtain ⟨i,hi,he,_⟩ := hx.witness
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  have hn := hx.row
  rw [←ha] at hn
  rw [←ha,smul_dotProduct]
  exact smul_ne_zero (smul_ne_zero_iff.mp hn).1 (h.dark_axis hq hi)

theorem DarkProduct.apart {d : Frame h} (hx : d.DarkProduct x t) (hj : j ∈ h.light) :
    Apart F₃ (h.x j) x := by
  obtain ⟨q,hq⟩ := h.has_plane
  exact axis_apart (h.x_ne hj.1) (h.light_axis hq hj) (hx.off hq)

theorem DarkProduct.tile {d : Frame h} (hx : d.DarkProduct x t) (w y : V F₃) :
    x ᵥ* h.tile w (d.linear t) y = 0 := by
  obtain ⟨i,hi,he,hf⟩ := hx.witness
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  obtain ⟨b,hb⟩ := mem_span_singleton.mp hf
  rw [←ha,←hb,d.linear_smul,h.tile_smul,smul_vecMul,vecMul_smul,d.dark_zero hi,
    smul_zero,smul_zero]

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Balanced

variable {d : Frame h} (p : d.Balanced i j k l r v u g)
include p

theorem shadow (hx : x ≠ 0) (ht : t ≠ 0)
    (hh : t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.B₀) = 0)
    (he : ∀ w, d.residueRow (d.coord 0) x t w 1 = 0) :
    d.DarkProduct x t := by
  obtain ⟨X,Y,Z,a,b,c,hp⟩ := p.expansion
  refine ⟨hp.annihilates p.large p.erase ?_ he,hx,ht⟩
  rw [d.response_top,d.val_same,one_smul,←A₀,p.row_A,smul_smul]
  exact hh

theorem r_dark : d.DarkProduct r ![-1,1,0] := by
  apply p.shadow p.r_ne (fun hn => one_ne_zero (show (1 : F₃) = 0 from congrFun hn 1))
  · change (-1 : F₃) • r + ((1 : F₃) * (r ⬝ᵥ u)) • r + (0 : F₃) • _ = 0
    rw [p.ru,neg_one_smul,one_mul,one_smul,zero_smul,add_zero,neg_add_cancel]
  intro w
  rw [residueRow,p.r_left,smul_zero,zero_add]
  exact zero_smul _ _

theorem reading (ht : d.Reading j t) :
    t 0 • h.x j + (t 1 * (h.x j ⬝ᵥ u)) • r + t 2 • (h.x j ᵥ* d.B₀) = 0 :=
  p.response (d.reading_off p.pivot p.off ht)

end Balanced

end Frame

namespace Board

variable {I : Type} [Fintype I] (h : Board I) {i j k l : I} {m n o : Axis}
    {X Y Z D E : M F₃} {x y z u v w q r : V F₃} {α β γ : F₃} {t g e f : Set I}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem in_light (hq : h.Separated q) (hi : i ∈ h.light) : h.x i ∈ normal (F₃ ∙ q) :=
  dot_at_line.mpr ((dotProduct_comm _ _).trans (h.light_axis hq hi))

theorem ray_into (hi : i ∈ h.s) (hu : h.x i ∈ F₃ ∙ u) (hx : x ∈ F₃ ∙ u) :
    x ∈ F₃ ∙ h.x i := by
  have hn : u ≠ 0 := by
    intro hh
    simp [hh] at hu
    exact h.x_ne hi hu
  exact (line_of_mem hu (h.x_ne hi) (finrank_span_singleton hn).le).le hx

theorem light_other (hq : h.Separated q) (hi : i ∈ h.light) (hj : j ∈ h.light)
    (hn : j ∉ h.group i) (hx : x ⬝ᵥ q = 0)
    (ha : x ∉ F₃ ∙ h.x i) (hb : x ∉ F₃ ∙ h.x j) :
    x ∈ F₃ ∙ (h.x i + h.x j) ∨ x ∈ F₃ ∙ (h.x i - h.x j) := by
  obtain ⟨a,b,he⟩ := plane_sum (normal_two hq.nz).le (h.apart_other hi.1 ⟨hj.1,hn⟩)
    (h.in_light hq hi) (h.in_light hq hj) (dot_at_line.mpr ((dotProduct_comm _ _).trans hx))
  have ha' : a ≠ 0 := by
    intro hn
    rw [hn,zero_smul,zero_add] at he
    exact hb (mem_span_singleton.mpr ⟨_,he.symm⟩)
  have hb' : b ≠ 0 := by
    intro hn
    rw [hn,zero_smul,add_zero] at he
    exact ha (mem_span_singleton.mpr ⟨_,he.symm⟩)
  rcases Scalar.signs a b ha' hb' with hs|hs <;> subst b
  · exact Or.inl (mem_span_singleton.mpr ⟨a,by rw [smul_add,←he]⟩)
  exact Or.inr (mem_span_singleton.mpr ⟨a,by rw [smul_sub,he,neg_smul,sub_eq_add_neg]⟩)

theorem four_rays (hq : h.Separated q) (ht : h.Distinct i j k l) (hx : x ⬝ᵥ q = 0)
    (ha : x ∉ F₃ ∙ h.x i) : x ∈ F₃ ∙ h.x j ∨ x ∈ F₃ ∙ h.x k ∨ x ∈ F₃ ∙ h.x l := by
  by_cases hb : x ∈ F₃ ∙ h.x j
  · exact Or.inl hb
  right
  rcases h.light_other hq ht.a ht.b ht.ba hx ha hb with he|he <;>
    rcases h.light_ratio ht.a ht.b ht.ba ht.c ht.ca ht.cb with hf|hf <;>
    rcases h.light_ratio ht.a ht.b ht.ba ht.d ht.da ht.db with hg|hg <;>
    first | exact Or.inl (h.ray_into ht.c.1 hf he)
          | exact Or.inr (h.ray_into ht.d.1 hg he)
          | exact (ht.dc (h.same_group ht.c.1 ht.d.1 hf hg)).elim

end Board

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Balanced

variable {d : Frame h} (p : d.Balanced i j k l r v u g)
include p

theorem another : ∃ o₀ ∈ h.dark, h.x o₀ ∉ F₃ ∙ r ∧ d.coeffs o₀ 1 ≠ 0 := by
  obtain ⟨i₀,hi,he,_⟩ := p.r_dark.witness
  obtain ⟨i₁,hj,hn,ht⟩ := d.another hi 1
  refine ⟨i₁,hj,?_,ht⟩
  intro hx
  exact (d.dark_apart hi hj hn.symm).2 ((span_singleton_le_iff_mem _ _).mpr he hx)

theorem inside_last (hj : o₀ ∈ h.dark) (hv : h.x o₀ ⬝ᵥ v = 0)
    : d.coeffs o₀ 2 ≠ 0 := by
  intro hn
  have he := p.dark_scalar hj
  rw [hv,mul_zero,zero_add] at he
  have hh := p.dark_response hj
  rw [hn,he,zero_smul,zero_smul,add_zero,add_zero] at hh
  have hm := (smul_eq_zero.mp hh).resolve_right (h.x_ne hj.1)
  have hl := d.leg_linear o₀
  rw [d.linear_full,hm,hn,zero_smul,zero_smul,zero_add,add_zero] at hl
  exact d.leg_basis hj 1 (mem_span_singleton.mpr ⟨_,hl⟩)

theorem inside_orth (hj : o₀ ∈ h.dark) (hv : h.x o₀ ⬝ᵥ v = 0)
    (ht : d.coeffs o₀ 1 ≠ 0) : h.x o₀ ⬝ᵥ u = 0 ∧ h.x o₀ ⬝ᵥ d.B₀ *ᵥ u = 0 := by
  have he := p.dark_scalar hj
  rw [hv,mul_zero,zero_add] at he
  have hu := (mul_eq_zero.mp he).resolve_left ht
  have hh := congrArg (· ⬝ᵥ u) (p.dark_response hj)
  rw [he,zero_smul,add_zero,add_dotProduct,smul_dotProduct,smul_dotProduct,hu,
    smul_zero,zero_add,zero_dotProduct,←dotProduct_mulVec] at hh
  exact ⟨hu,(smul_eq_zero.mp hh).resolve_left (p.inside_last hj hv)⟩

theorem response_ray (hx : x ∈ F₃ ∙ h.x j) :
    ∃ t : V F₃, t ≠ 0 ∧
      t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.B₀) = 0 := by
  obtain ⟨t,ht⟩ := p.read
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
  refine ⟨t,ht.ne,?_⟩
  have he := congrArg (a • ·) (p.reading ht)
  rw [smul_add,smul_add,smul_zero] at he
  rw [smul_dotProduct,smul_eq_mul,smul_vecMul,smul_comm (t 0) a,smul_comm (t 2) a,
    mul_left_comm (t 1) a,←smul_smul]
  exact he

theorem response_light (hq : h.Separated q) (hx : x ⬝ᵥ q = 0) (hn : x ∉ F₃ ∙ h.x i) :
    ∃ t : V F₃, t ≠ 0 ∧
      t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.B₀) = 0 := by
  rcases h.four_rays hq p.diff hx hn with he|he|he
  · exact p.response_ray he
  · exact p.left.response_ray he
  exact p.right.left.response_ray he

theorem ray_equal (ht : t 0 • x + (t 1 * (x ⬝ᵥ u)) • r + t 2 • (x ᵥ* d.B₀) = 0)
    (hu : x ⬝ᵥ u = 1) (hv : x ⬝ᵥ v = 1) :
    t 0 • (x - r) + t 2 • (x ᵥ* d.B₀) = 0 := by
  have he := p.scalar ht
  rw [hu,hv,mul_one,mul_one] at he
  rw [smul_sub,sub_eq_add_neg]
  rwa [hu,mul_one,eq_neg_of_add_eq_zero_right he,neg_smul] at ht

theorem BBu : d.B₀ *ᵥ d.B₀ *ᵥ u = u := by rw [p.col_BB,p.gu,zero_smul,sub_zero]

theorem tangent (hq : h.Separated q) (hx : x ⬝ᵥ q = 0) (hn : x ∉ F₃ ∙ h.x i)
    (hu : x ⬝ᵥ u = 1) (hv : x ⬝ᵥ v = 1) (hb : (x - r) ⬝ᵥ d.B₀ *ᵥ u = 0) : False := by
  obtain ⟨t,ht,he⟩ := p.response_light hq hx hn
  have hh := p.ray_equal he hu hv
  have ha := congrArg (· ⬝ᵥ d.B₀ *ᵥ u) hh
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,hb,smul_zero,zero_add,
    ←dotProduct_mulVec,p.BBu,hu,smul_eq_mul,mul_one,zero_dotProduct] at ha
  have hd : x ≠ r := fun hk => p.r_dark.off hq (hk ▸ hx)
  rw [ha,zero_smul,add_zero] at hh
  have hz := (smul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hd)
  have hc := p.scalar he
  rw [hu,hv,hz,zero_mul,zero_add,mul_one] at hc
  apply ht
  ext m
  fin_cases m
  · exact hz
  · exact hc
  exact ha

theorem no_tangent (hi : h.x i ⬝ᵥ v = 0)
    (hj : o₀ ∈ h.dark) (hv : h.x o₀ ⬝ᵥ v = 0)
    (ht : d.coeffs o₀ 1 ≠ 0) : False := by
  obtain ⟨q,hq⟩ := h.has_plane
  obtain ⟨hu,hb⟩ := p.inside_orth hj hv ht
  let a := (r ⬝ᵥ q) / (h.x o₀ ⬝ᵥ q)
  let x := r - a • h.x o₀
  have hx : x ⬝ᵥ q = 0 := by
    unfold x a
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ (h.dark_axis hq hj),sub_self]
  have hw : x ⬝ᵥ v = 1 := by rw [sub_dotProduct,smul_dotProduct,hv,smul_zero,sub_zero,p.rv]
  refine p.tangent hq hx ?_ ?_ hw ?_
  · intro hn
    obtain ⟨b,hb⟩ := mem_span_singleton.mp hn
    rw [←hb,smul_dotProduct,hi,smul_zero] at hw
    exact zero_ne_one hw
  · rw [sub_dotProduct,smul_dotProduct,hu,smul_zero,sub_zero,p.ru]
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,hb,smul_zero,sub_zero,sub_self]

theorem bottom_test (x t w : V F₃) :
    (x ᵥ* h.tile w (d.linear t) (d.q 1)) ⬝ᵥ v =
      ((t 0 + t 1) * d.values w 1 - t 2 * (d.values w 2 + g ⬝ᵥ d.H w *ᵥ v)) * (x ⬝ᵥ v) := by
  rw [d.response_bottom,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,sub_dotProduct,neg_dotProduct,smul_dotProduct,
    p.P_test,p.P_scalar,p.H_test,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem dark_test (hj : o₀ ∈ h.dark) (hv : h.x o₀ ⬝ᵥ v ≠ 0) (w : V F₃) :
    (d.coeffs o₀ 0 + d.coeffs o₀ 1) * d.values w 1 =
      d.coeffs o₀ 2 * (d.values w 2 + g ⬝ᵥ d.H w *ᵥ v) := by
  have he := p.bottom_test (h.x o₀) (d.coeffs o₀) w
  rw [d.dark_zero hj,zero_dotProduct] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hv)

theorem dark_of_beta (hi : h.x i ⬝ᵥ v = 0) :
    ∃ o₀ ∈ h.dark, h.x o₀ ⬝ᵥ v ≠ 0 ∧ d.coeffs o₀ 2 ≠ 0 := by
  obtain ⟨o₀,hj,hn,ht⟩ := p.another
  have hv : h.x o₀ ⬝ᵥ v ≠ 0 := fun hh => p.no_tangent hi hj hh ht
  refine ⟨o₀,hj,hv,?_⟩
  intro hh
  have he := p.dark_test hj hv (d.coord 1)
  rw [d.val_same,mul_one,hh,zero_mul] at he
  have ha := p.dark_response hj
  rw [hh,zero_smul,add_zero] at ha
  have hb : d.coeffs o₀ 0 ≠ 0 := by
    intro hx
    rw [hx,zero_add] at he
    exact ht he
  apply hn
  rw [←Submodule.smul_mem_iff _ hb,eq_neg_of_add_eq_zero_left ha]
  exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))

theorem beta_mid (hi : h.x i ⬝ᵥ v ≠ 0) (he : h.Screen i y) : y ⬝ᵥ d.r 1 ≠ 0 := by
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 1)
  have ht := p.graph_second hx
  intro hn
  rw [hn,zero_mul,d.val_same,one_mul] at ht
  exact hi ht.symm

theorem beta_eta (hi : h.x i ⬝ᵥ v ≠ 0) :
    ∃ α, ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = α * d.values w 1 := by
  obtain ⟨y,he⟩ := h.screen p.heavy
  have hn := p.beta_mid hi he
  refine ⟨-(y ⬝ᵥ d.r 2) / (y ⬝ᵥ d.r 1),?_⟩
  intro w
  obtain ⟨x,hx⟩ := d.graph p.pivot he w
  apply mul_right_cancel₀ hi
  rw [mul_assoc,←p.graph_second hx,←mul_assoc,div_mul_cancel₀ _ hn,
    neg_mul,p.graph_third hx,neg_mul,neg_neg]

theorem eta : ∃ α, ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = α * d.values w 1 := by
  by_cases hi : h.x i ⬝ᵥ v = 0
  · obtain ⟨o₀,hj,hv,hn⟩ := p.dark_of_beta hi
    refine ⟨(d.coeffs o₀ 0 + d.coeffs o₀ 1) / d.coeffs o₀ 2,?_⟩
    intro w
    apply mul_left_cancel₀ hn
    rw [←p.dark_test hj hv,←mul_assoc,mul_div_cancel₀ _ hn]
  exact p.beta_eta hi

theorem g_dark (ha : ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = α * d.values w 1) :
    d.DarkProduct g ![0,α,1] := by
  apply p.shadow p.g_ne (fun hn => one_ne_zero (show (1 : F₃) = 0 from congrFun hn 2))
  · change (0 : F₃) • g + (α * (g ⬝ᵥ u)) • r + (1 : F₃) • _ = 0
    rw [p.gu,p.gB,mul_zero,zero_smul,zero_smul,one_smul,add_zero,add_zero]
  intro w
  rw [residueRow,p.g_left,p.g_right,ha]
  change α • (d.values w 1 • g) + (1 : F₃) • _ = 0
  rw [one_smul,smul_smul,neg_smul,add_neg_cancel]

theorem g_top (ha : ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = α * d.values w 1) (w : V F₃) :
    α • (g ᵥ* d.S w) = -((g ⬝ᵥ d.H w *ᵥ v) • g) := by
  have he := (p.g_dark ha).tile w (d.q 0)
  rw [d.response_top,(p.H_eigen w).2] at he
  change (0 : F₃) • _ + α • _ + (1 : F₃) • _ = 0 at he
  rw [zero_smul,zero_add,one_smul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem eta_ne (ha : ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = α * d.values w 1) : α ≠ 0 := by
  have ht := ha (d.coord 2)
  rw [d.val_same,d.val_off (show (2 : Axis) ≠ 1 by decide),mul_zero] at ht
  have he := p.g_top ha (d.coord 2)
  intro hn
  rw [hn,zero_smul,eq_neg_of_add_eq_zero_right ht,neg_one_smul,neg_neg] at he
  exact p.g_ne he.symm

theorem normalize :
    ∃ e : Frame h, e.Balanced i j k l r v u g ∧
      ∀ w, e.values w 2 + g ⬝ᵥ e.H w *ᵥ v = e.values w 1 := by
  obtain ⟨α,ha⟩ := p.eta
  have hn := p.eta_ne ha
  have hs : α * α = 1 := (show ∀ x : F₃, x ≠ 0 → x * x = 1 by decide) α hn
  let a := (![1,1,α] : V F₃)
  have he : ∀ m, a m ≠ 0 := by
    intro m
    fin_cases m
    · exact one_ne_zero
    · exact one_ne_zero
    exact hn
  let e := d.scale a he
  have h₀ : a 0 = 1 := rfl
  have h₁ : a 1 = 1 := rfl
  have h₂ : a 2 = α := rfl
  have hc : e.coord 0 = d.coord 0 := d.scale_coord _ _ h₀
  have hh : ∀ w, e.H w = α • d.H w := by
    intro w
    rw [H,d.scale_M₀,h₂]
  have hb : e.B₀ = α • d.B₀ := by rw [B₀,hc,hh]
  refine ⟨e,⟨⟨?_,?_,?_,p.ru,p.rv,p.gv,?_,?_,?_⟩,p.even⟩,?_⟩
  · rw [Solo,hc]
    exact p.solo
  · rw [A₀,hc,S,d.scale_M₀,h₁,one_smul]
    exact p.A
  · rw [C₀,hc,P,d.scale_M₀,h₀,one_smul]
    exact p.C
  · rw [hb,smul_mulVec,p.Bv,smul_zero]
  · rw [hb,vecMul_smul,p.gB,smul_zero]
  · rw [hb,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,one_smul,p.B₂]
  intro w
  rw [d.scale_values,d.scale_values,h₂,h₁,one_mul,hh,smul_mulVec,dotProduct_smul,
    smul_eq_mul,←mul_add,ha,←mul_assoc,hs,one_mul]

end Balanced

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Steady (i j k l : I) (r v u g : V F₃) : Prop extends d.Balanced i j k l r v u g where
  eta_one : ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = d.values w 1

include d in
theorem steady (ht : h.Even i j k l) :
    ∃ (e : Frame h) (r v u g : V F₃), e.Steady i j k l r v u g := by
  obtain ⟨e,r,v,u,g,p⟩ := d.balanced ht
  obtain ⟨f,hf,ha⟩ := p.normalize
  exact ⟨f,r,v,u,g,hf,ha⟩

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Steady

variable {d : Frame h} (p : d.Steady i j k l r v u g)
include p

theorem left : d.Steady i k j l r v u g := ⟨p.toBalanced.left,p.eta_one⟩
theorem right : d.Steady i j l k r v u g := ⟨p.toBalanced.right,p.eta_one⟩

theorem eta : ∀ w, d.values w 2 + g ⬝ᵥ d.H w *ᵥ v = 1 * d.values w 1 := by
  intro w
  rw [one_mul,p.eta_one]

theorem g_dark : d.DarkProduct g ![0,1,1] := p.toBalanced.g_dark p.eta

theorem g_last : g ⬝ᵥ d.H (d.coord 2) *ᵥ v = -1 := by
  have he := p.eta_one (d.coord 2)
  rw [d.val_same,d.val_off (show (2 : Axis) ≠ 1 by decide)] at he
  exact eq_neg_of_add_eq_zero_right he

theorem gS : g ᵥ* d.S (d.coord 2) = g := by
  have he := p.g_top p.eta (d.coord 2)
  rwa [one_smul,p.g_last,neg_one_smul,neg_neg] at he

theorem row_test (x t w : V F₃) :
    (x ᵥ* h.tile w (d.linear t) (d.q 1)) ⬝ᵥ v =
      (t 0 + t 1 - t 2) * d.values w 1 * (x ⬝ᵥ v) := by
  rw [p.bottom_test,p.eta_one,←sub_mul]

omit p in
theorem residual (d : Frame h) : ∃ o₀ ∈ h.dark, d.coeffs o₀ 0 + d.coeffs o₀ 1 - d.coeffs o₀ 2 ≠ 0 := by
  by_contra! hne
  have he := d.coeff_total (t:=![1,1,-1]) (by
    intro o₀ ho
    rw [dotProduct,Fin.sum_univ_three]
    change _ * 1 + _ * 1 + _ * -1 = 0
    rw [mul_one,mul_one,mul_neg_one,←sub_eq_add_neg,hne o₀ ho])
  exact one_ne_zero (show (1 : F₃) = 0 from congrFun he 0)

theorem last_in (ho : o₀ ∈ h.dark) (hn : d.coeffs o₀ 0 + d.coeffs o₀ 1 - d.coeffs o₀ 2 ≠ 0) :
    h.x o₀ ⬝ᵥ v = 0 := by
  have he := p.row_test (h.x o₀) (d.coeffs o₀) (d.coord 1)
  rw [d.dark_zero ho,zero_dotProduct,d.val_same,mul_one] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

theorem last_inside : ∃ o₀ ∈ h.dark, h.x o₀ ⬝ᵥ v = 0 := by
  obtain ⟨o₀,ho,hn⟩ := residual d
  exact ⟨o₀,ho,p.last_in ho hn⟩

theorem separated (ha : i₀ ∈ h.light) (hb : i₁ ∈ h.light) (hn : i₁ ∉ h.group i₀)
    (hx : h.x i₀ ⬝ᵥ v = 0) : h.x i₁ ⬝ᵥ v ≠ 0 := by
  intro hy
  obtain ⟨o₀,ho,he⟩ := p.last_inside
  apply h.light_away (L:=normal (F₃ ∙ v)) ha hb hn _ _ (normal_two p.v_ne).le ho
  all_goals rw [dot_at_line,dotProduct_comm]
  all_goals assumption

theorem full_response (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) : t 0 + t 1 = t 2 := by
  have he := p.row_test (h.x j) t (d.coord 2)
  rw [d.val_off (show (2 : Axis) ≠ 1 by decide),mul_zero,zero_mul] at he
  have hs := h.regular_scale ht.regular ht.window hw (d.coord 1) (d.q 1)
  have hu := p.row_test (h.x j) t (d.coord 1)
  rw [hs,smul_dotProduct,he,smul_zero,d.val_same,mul_one] at hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_right hx)

theorem nonzero_first (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) : t 0 ≠ 0 := by
  intro hn
  have he := p.full_response hw ht hx
  rw [hn,zero_add] at he
  have ha := p.scalar (p.reading ht)
  rw [hn,zero_mul,zero_add] at ha
  have hh := p.reading ht
  rw [hn,zero_smul,zero_add,ha,zero_smul,zero_add] at hh
  have h₂ : t 2 ≠ 0 := by
    intro ht'
    apply ht.ne
    ext m
    fin_cases m
    · exact hn
    · exact he.trans ht'
    exact ht'
  have hg := p.row_BB (h.x j)
  rw [(smul_eq_zero.mp hh).resolve_left h₂,zero_vecMul,eq_comm,sub_eq_zero] at hg
  exact (p.g_dark.apart p.active).symm.2 (mem_span_singleton.mpr ⟨_,hg.symm⟩)

theorem nonzero_middle (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) : t 1 ≠ 0 := by
  intro hn
  have he := p.scalar (p.reading ht)
  rw [hn,zero_mul,add_zero] at he
  exact mul_ne_zero (p.nonzero_first hw ht hx) hx he

theorem nonzero_last (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) : t 2 ≠ 0 := by
  intro hn
  have he := p.reading ht
  rw [hn,zero_smul,add_zero] at he
  apply (p.r_dark.apart p.active).symm.2
  rw [←Submodule.smul_mem_iff _ (p.nonzero_first hw ht hx),eq_neg_of_add_eq_zero_left he]
  exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))

theorem diagonal (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) : t 0 = t 1 ∧ t 2 = -t 0 := by
  have he := p.full_response hw ht hx
  rcases Scalar.signs _ _ (p.nonzero_first hw ht hx) (p.nonzero_middle hw ht hx) with ha|ha
  · rw [ha] at he
    exact ⟨ha.symm,he.symm.trans ((show ∀ a : F₃, a + a = -a from by decide) _)⟩
  rw [ha,add_neg_cancel] at he
  exact (p.nonzero_last hw ht hx he.symm).elim

theorem diag_u (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) : h.x j ⬝ᵥ u = -(h.x j ⬝ᵥ v) := by
  have he := p.scalar (p.reading ht)
  rw [←(p.diagonal hw ht hx).1,←mul_add] at he
  exact eq_neg_of_add_eq_zero_right
    ((mul_eq_zero.mp he).resolve_left (p.nonzero_first hw ht hx))

theorem diag_B (hw : h.weight (d.coord 2) j ≠ 0) (ht : d.Reading j t)
    (hx : h.x j ⬝ᵥ v ≠ 0) :
    h.x j ᵥ* d.B₀ = h.x j - (h.x j ⬝ᵥ v) • r := by
  have he := p.reading ht
  obtain ⟨ha,hb⟩ := p.diagonal hw ht hx
  rw [←ha,hb,←smul_smul,neg_smul,←smul_add,←sub_eq_add_neg,←smul_sub,
    p.diag_u hw ht hx,neg_smul,←sub_eq_add_neg] at he
  exact (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (p.nonzero_first hw ht hx))).symm

theorem left_sum {a b c : Axis → V F₃}
    (he : d.Expansion i j k l (d.coord 0) X Y Z a b c) :
    h.weight (d.coord 2) j • dy (d.project (d.coord 0) 1 X) (a 1) +
    h.weight (d.coord 2) k • dy (d.project (d.coord 0) 1 Y) (b 1) +
    h.weight (d.coord 2) l • dy (d.project (d.coord 0) 1 Z) (c 1) = 0 := by
  rw [←he.eq,p.left_bottom,d.val_off (show (2 : Axis) ≠ 1 by decide),zero_smul]

omit p in
theorem S_sum {a b c : Axis → V F₃}
    (he : d.Expansion i j k l (d.coord 0) X Y Z a b c) :
    d.S (d.coord 2) =
    h.weight (d.coord 2) j • dy (d.project (d.coord 0) 1 X) (a 0) +
    h.weight (d.coord 2) k • dy (d.project (d.coord 0) 1 Y) (b 0) +
    h.weight (d.coord 2) l • dy (d.project (d.coord 0) 1 Z) (c 0) := by
  rw [←he.eq,d.left_top,d.val_off (show (2 : Axis) ≠ 0 by decide),zero_smul,sub_zero]

theorem no_double (hk : h.weight (d.coord 2) k = 0)
    (hl : h.weight (d.coord 2) l = 0) : False := by
  obtain ⟨X,Y,Z,a,b,c,he⟩ := p.expansion
  have hh := p.left_sum he
  rw [hk,hl,zero_smul,zero_smul,add_zero,add_zero] at hh
  have ht := he.three p.large p.erase
  have hn : d.project (d.coord 0) 1 X ≠ 0 := by
    intro hm
    apply ht.x_ne
    rw [hm,mulVec_zero]
  have hj := (smul_eq_zero.mp hh).resolve_right (dy_ne hn ht.u_ne)
  apply p.g_ne
  rw [←p.gS,S_sum he,hj,hk,hl,zero_smul,zero_smul,zero_smul,add_zero,add_zero,vecMul_zero]

end Steady

end Frame

namespace Row

variable {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

theorem common_col (hu : u ≠ 0) (hh : α • dy x u + β • dy y v = 0) : α • x ∈ F₃ ∙ y := by
  obtain ⟨t,ht⟩ := dual_vector hu
  have he := congrArg (· *ᵥ t) hh
  rw [add_mulVec,smul_mulVec,smul_mulVec,dy_project,dy_project,
    ht,one_smul,smul_smul,zero_mulVec] at he
  exact mem_span_singleton.mpr ⟨-(β * (v ⬝ᵥ t)),by
    rw [neg_smul];exact (eq_neg_of_add_eq_zero_left he).symm⟩

theorem two_rank (hu : u ≠ 0) (hh : α • dy x u + β • dy y v = 0)
    (r g : V F₃) : (α • dy x r + β • dy y g).rank ≤ 1 := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (common_col hu hh)
  rw [dy,dy,←smul_vecMulVec,←ha,smul_vecMulVec,←vecMulVec_smul,
    ←vecMulVec_smul,←vecMulVec_add]
  exact Matrix.rank_vecMulVec_le _ _

end Row

namespace Frame

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Steady

variable {d : Frame h} (p : d.Steady i j k l r v u g)
include p

theorem small (hl : h.weight (d.coord 2) l = 0) : (d.S (d.coord 2)).rank ≤ 1 := by
  obtain ⟨X,Y,Z,a,b,c,he⟩ := p.expansion
  have hh := p.left_sum he
  rw [hl,zero_smul,add_zero] at hh
  rw [S_sum he,hl,zero_smul,add_zero]
  exact Row.two_rank (he.three p.large p.erase).u_ne hh _ _

theorem small_row (hl : h.weight (d.coord 2) l = 0) (x : V F₃) :
    x ᵥ* d.S (d.coord 2) ∈ F₃ ∙ g := by
  have he : g ∈ rPart (d.S (d.coord 2)) := ⟨g,p.gS⟩
  have ht := line_of_mem he p.g_ne ((rPart_dim _).le.trans (p.small hl))
  exact ht.le ⟨x,rfl⟩

theorem beta_ratio (hi : h.x i ⬝ᵥ v ≠ 0) (he : h.Screen i y) :
    y ⬝ᵥ d.r 2 = -(y ⬝ᵥ d.r 1) := by
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 1)
  have ht := p.graph_second hx
  have hh := p.graph_third hx
  rw [d.val_same,one_mul] at ht
  rw [p.eta_one,d.val_same,neg_one_mul] at hh
  have hn := right_ne_zero_of_mul (ht ▸ hi)
  apply mul_right_cancel₀ hn
  rw [neg_mul,ht,hh]

theorem beta_C (hi : h.x i ⬝ᵥ v ≠ 0) :
    h.x i ᵥ* d.C₀ = h.x i ᵥ* d.S (d.coord 2) ᵥ* d.C₀ := by
  obtain ⟨y,he⟩ := h.screen p.heavy
  obtain ⟨x,hx⟩ := d.graph p.pivot he (d.coord 2)
  have hh := hx.third
  have ht := hx.second
  rw [d.val_off (show (2 : Axis) ≠ 1 by decide),zero_smul,zero_sub,←C₀] at ht
  rw [d.val_same,one_smul,←C₀,p.row_plus,p.H_test,p.g_last,neg_one_mul,neg_smul,
    sub_neg_eq_add,add_comm,←sub_eq_add_neg,←p.row_C,p.beta_ratio hi he,neg_smul,
    ←ht,neg_neg] at hh
  exact hh

theorem beta_span (hi : h.x i ⬝ᵥ v ≠ 0) (hl : h.weight (d.coord 2) l = 0) :
    h.x i ∈ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃) := by
  have he : h.x i - h.x i ᵥ* d.S (d.coord 2) ∈ Row.eig d.C₀ 0 := by
    rw [Row.zero,sub_vecMul,sub_eq_zero,p.beta_C hi]
  exact Submodule.mem_sup.mpr ⟨_,p.zero_le he,_,p.small_row hl _,sub_add_cancel _ _⟩

end Steady

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}

structure Useful (r v u g x : V F₃) : Prop where
  live : x ⬝ᵥ v ≠ 0
  cut : x ⬝ᵥ u = -(x ⬝ᵥ v)
  action : x ᵥ* d.B₀ = x - (x ⬝ᵥ v) • r ∨ x ∈ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃)

theorem Useful.kill {d : Frame h} (hx : d.Useful r v u g x) :
    x ∈ normal (F₃ ∙ (u + v)) := by
  rw [dot_at_line,dotProduct_comm,dotProduct_add,hx.cut,neg_add_cancel]

end

section

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
    {o₀ i₀ i₁ i₂ : I}

namespace Steady

variable {d : Frame h} (p : d.Steady i j k l r v u g)
include p

theorem beta_cut (hi : h.x i ⬝ᵥ v ≠ 0) (hl : h.weight (d.coord 2) l = 0) :
    h.x i ⬝ᵥ u = -(h.x i ⬝ᵥ v) := by
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (p.beta_span hi hl)
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
  have ha : a ≠ 0 := by
    intro hn
    rw [hn,zero_smul,zero_add] at he
    exact (p.g_dark.apart p.live).symm.2 (mem_span_singleton.mpr ⟨_,he⟩)
  have hb : b ≠ 0 := by
    intro hn
    rw [hn,zero_smul,add_zero] at he
    exact (p.r_dark.apart p.live).symm.2 (mem_span_singleton.mpr ⟨_,he⟩)
  rw [←he,add_dotProduct,smul_dotProduct,smul_dotProduct,p.ru,p.gu,smul_zero,
    smul_eq_mul,mul_one,add_zero,add_dotProduct,smul_dotProduct,smul_dotProduct,
    p.rv,p.gv,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  rw [←he,add_dotProduct,smul_dotProduct,smul_dotProduct,p.rv,p.gv,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one] at hi
  rcases Scalar.signs a b ha hb with hs|hs
  · rw [hs]
    exact (show ∀ x : F₃, x = -(x + x) from by decide) _
  exact (hi (by rw [hs,add_neg_cancel])).elim

theorem beta (hi : h.x i ⬝ᵥ v ≠ 0) (hl : h.weight (d.coord 2) l = 0) :
    d.Useful r v u g (h.x i) :=
  ⟨hi,p.beta_cut hi hl,Or.inr (p.beta_span hi hl)⟩

theorem useful (hj : h.x j ⬝ᵥ v ≠ 0) (hw : h.weight (d.coord 2) j ≠ 0) :
    d.Useful r v u g (h.x j) := by
  obtain ⟨t,ht⟩ := p.read
  exact ⟨hj,p.diag_u hw ht hj,Or.inl (p.diag_B hw ht hj)⟩

theorem ordered : ∃ a b c, d.Steady i a b c r v u g ∧
    h.weight (d.coord 2) a ≠ 0 ∧ h.weight (d.coord 2) b ≠ 0 := by
  by_cases hj : h.weight (d.coord 2) j = 0
  · exact ⟨k,l,j,p.left.right,fun hk => p.right.left.no_double hj hk,
      fun hl => p.left.no_double hj hl⟩
  by_cases hk : h.weight (d.coord 2) k = 0
  · exact ⟨j,l,k,p.right,hj,fun hl => p.no_double hk hl⟩
  exact ⟨j,k,l,p,hj,hk⟩

theorem two_useful (hj : h.weight (d.coord 2) j ≠ 0) (hk : h.weight (d.coord 2) k ≠ 0) :
    ∃ a ∈ h.light, ∃ b ∈ h.light, b ∉ h.group a ∧ d.Useful r v u g (h.x a) ∧
      d.Useful r v u g (h.x b) := by
  have hd := p.diff
  by_cases hu : h.x j ⬝ᵥ v = 0
  · have hb := p.left.useful (p.separated hd.b hd.c hd.cb hu) hk
    by_cases hl : h.weight (d.coord 2) l = 0
    · have ha := p.beta (p.separated hd.b hd.a (h.off_symm hd.b.1 hd.ba) hu) hl
      exact ⟨i,hd.a,k,hd.c,hd.ca,ha,hb⟩
    exact ⟨k,hd.c,l,hd.d,hd.dc,hb,p.right.left.useful (p.separated hd.b hd.d hd.db hu) hl⟩
  have ha := p.useful hu hj
  by_cases hv : h.x k ⬝ᵥ v = 0
  · by_cases hl : h.weight (d.coord 2) l = 0
    · have hb := p.beta (p.separated hd.c hd.a (h.off_symm hd.c.1 hd.ca) hv) hl
      exact ⟨i,hd.a,j,hd.b,hd.ba,hb,ha⟩
    exact ⟨j,hd.b,l,hd.d,hd.db,ha,p.right.left.useful (p.separated hd.c hd.d hd.dc hv) hl⟩
  exact ⟨j,hd.b,k,hd.c,hd.cb,ha,p.left.useful hv hk⟩

theorem pair : ∃ a ∈ h.light, ∃ b ∈ h.light, b ∉ h.group a ∧ d.Useful r v u g (h.x a) ∧
    d.Useful r v u g (h.x b) := by
  obtain ⟨a,b,c,hp,hj,hk⟩ := p.ordered
  exact hp.two_useful hj hk

theorem plane_dim : finrank F₃ (normal (F₃ ∙ (u + v))) = 2 := by
  apply normal_two
  intro hn
  have he := congrArg (g ⬝ᵥ ·) hn
  rw [dotProduct_add,p.gu,p.gv,zero_add,dotProduct_zero] at he
  exact one_ne_zero he

theorem dark_tilt (ho : o₀ ∈ h.dark) (hv : h.x o₀ ⬝ᵥ v = 0) : h.x o₀ ⬝ᵥ u ≠ 0 := by
  obtain ⟨a,ha,b,hb,hn,h₁,h₂⟩ := p.pair
  intro hh
  apply h.light_away ha hb hn h₁.kill h₂.kill p.plane_dim.le ho
  rw [dot_at_line,dotProduct_comm,dotProduct_add,hh,hv,add_zero]

theorem rg_dim : finrank F₃ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃) ≤ 2 := by
  have he := finrank_sup_add_finrank_inf_eq (F₃ ∙ r) (F₃ ∙ g)
  rw [finrank_span_singleton p.r_ne,finrank_span_singleton p.g_ne] at he
  omega

theorem action : ∃ x, x ∉ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃) ∧
    x ⬝ᵥ v ≠ 0 ∧ x ⬝ᵥ u = -(x ⬝ᵥ v) ∧
    x ᵥ* d.B₀ = x - (x ⬝ᵥ v) • r := by
  obtain ⟨a,ha,b,hb,hn,h₁,h₂⟩ := p.pair
  by_cases hx : h.x a ∈ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃)
  · have hy : h.x b ∉ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃) := by
      intro ht
      obtain ⟨o₀,ho,hr,_⟩ := p.r_dark.witness
      have hh := line_of_mem hr p.r_ne (finrank_span_singleton (h.x_ne ho.1)).le
      apply h.light_away ha hb hn hx ht p.rg_dim ho
      exact Submodule.mem_sup_left (hh.le (mem_span_singleton_self _))
    exact ⟨_,hy,h₂.live,h₂.cut,h₂.action.resolve_right hy⟩
  exact ⟨_,hx,h₁.live,h₁.cut,h₁.action.resolve_right hx⟩

theorem eigen (hx : x ⬝ᵥ v = 0) (hn : α - β ≠ 0)
    (he : α • x + β • (x ᵥ* d.B₀) = 0) : x ᵥ* d.B₀ = x := by
  have hh := congrArg (· ᵥ* d.B₀) he
  rw [add_vecMul,smul_vecMul,smul_vecMul,p.row_BB,hx,zero_smul,sub_zero,zero_vecMul] at hh
  apply smul_right_injective _ hn
  dsimp only
  rw [sub_smul,sub_smul]
  linear_combination (norm := abel) hh - he

theorem positive : ∃ n : V F₃, n ⬝ᵥ v = 0 ∧ n ⬝ᵥ u ≠ 0 ∧ n ᵥ* d.B₀ = n := by
  obtain ⟨o₀,ho,hn⟩ := residual d
  have hv := p.last_in ho hn
  have hu := p.dark_tilt ho hv
  have he := p.dark_scalar ho
  rw [hv,mul_zero,zero_add] at he
  rw [(mul_eq_zero.mp he).resolve_right hu,add_zero] at hn
  refine ⟨h.x o₀,hv,hu,p.eigen hv hn ?_⟩
  have ht := p.dark_response ho
  rwa [he,zero_smul,add_zero] at ht

omit p [Fintype I] in
theorem difference_ne (hx : x ∉ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃)) :
    x - (x ⬝ᵥ v) • g ≠ 0 := by
  intro hn
  apply hx
  rw [sub_eq_zero.mp hn]
  exact Submodule.mem_sup_right (mem_span_singleton.mpr ⟨_,rfl⟩)

theorem differences (hx : x ∉ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃)) (hv : x ⬝ᵥ v ≠ 0) :
    Apart F₃ (x - (x ⬝ᵥ v) • g) (x - (x ⬝ᵥ v) • r) := by
  refine ⟨difference_ne (v:=v) hx,?_⟩
  intro he
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  have hn : 1 - a ≠ 0 := by
    intro hn
    rw [←sub_eq_zero.mp hn,one_smul,sub_right_inj] at ha
    have hg := p.gu
    rw [smul_right_injective _ hv ha,p.ru] at hg
    exact one_ne_zero hg
  apply hx
  rw [←Submodule.smul_mem_iff _ hn,sub_smul,one_smul]
  refine Submodule.mem_sup.mpr ⟨_,smul_mem _ (x ⬝ᵥ v) (mem_span_singleton_self r),
    _,neg_mem (smul_mem _ a (smul_mem _ (x ⬝ᵥ v) (mem_span_singleton_self g))),?_⟩
  rw [smul_sub] at ha
  linear_combination (norm := abel) ha

theorem differences_inside (x : V F₃) :
    x - (x ⬝ᵥ v) • g ∈ normal (F₃ ∙ v) ∧ x - (x ⬝ᵥ v) • r ∈ normal (F₃ ∙ v) := by
  constructor
  · rw [dot_at_line,dotProduct_comm,sub_dotProduct,smul_dotProduct,p.gv,smul_eq_mul,mul_one,sub_self]
  rw [dot_at_line,dotProduct_comm,sub_dotProduct,smul_dotProduct,p.rv,smul_eq_mul,mul_one,sub_self]

theorem exchange (he : x ᵥ* d.B₀ = x - (x ⬝ᵥ v) • r) :
    (x - (x ⬝ᵥ v) • g) ᵥ* d.B₀ = x - (x ⬝ᵥ v) • r ∧
    (x - (x ⬝ᵥ v) • r) ᵥ* d.B₀ = x - (x ⬝ᵥ v) • g := by
  constructor
  · rw [sub_vecMul,smul_vecMul,p.gB,smul_zero,sub_zero,he]
  rw [←he,p.row_BB]

theorem exchange_sum (hu : x ⬝ᵥ u = -(x ⬝ᵥ v)) :
    (x - (x ⬝ᵥ v) • g) ⬝ᵥ u + (x - (x ⬝ᵥ v) • r) ⬝ᵥ u = 0 := by
  rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,p.gu,p.ru,
    smul_zero,sub_zero,smul_eq_mul,mul_one,hu]
  exact (show ∀ a : F₃, -a + (-a - a) = 0 by decide) _

theorem exchange_plane (hx : x ∉ (F₃ ∙ r ⊔ F₃ ∙ g : Lines F₃)) (hv : x ⬝ᵥ v ≠ 0)
    (hu : x ⬝ᵥ u = -(x ⬝ᵥ v)) (he : x ᵥ* d.B₀ = x - (x ⬝ᵥ v) • r) :
    normal (F₃ ∙ v) ≤ normal (F₃ ∙ (u + d.B₀ *ᵥ u)) := by
  obtain ⟨ha,hb⟩ := p.differences_inside x
  obtain ⟨hc,hd⟩ := p.exchange he
  apply plane_subset (normal_two p.v_ne).le (p.differences hx hv) ha hb
  · rw [dot_at_line,dotProduct_comm,dotProduct_add,dotProduct_mulVec,hc,p.exchange_sum hu]
  rw [dot_at_line,dotProduct_comm,dotProduct_add,dotProduct_mulVec,hd,add_comm,p.exchange_sum hu]

theorem impossible : False := by
  obtain ⟨x,hx,hv,hu,he⟩ := p.action
  obtain ⟨n,hn,ht,hh⟩ := p.positive
  have ha := p.exchange_plane hx hv hu he
    (dot_at_line.mpr ((dotProduct_comm _ _).trans hn))
  rw [dot_at_line,dotProduct_comm,dotProduct_add,dotProduct_mulVec,hh] at ha
  exact ht ((show ∀ a : F₃, a + a = 0 → a = 0 by decide) _ ha)

end Steady

end

variable {I : Type} [Fintype I] {h : Board I} (d : Frame h) {i j k l : I} {m n o : Axis}
    {X Y Z D E A B C : M F₃} {x y z u v w q r t g f : V F₃} {α β γ : F₃}
    {L R Q : Lines F₃} {S T : Family F₃}
include d

theorem even (ht : h.Even i j k l) : False := by
  obtain ⟨e,r,v,u,g,p⟩ := d.steady ht
  exact p.impossible

theorem impossible : False := by
  obtain ⟨i,hi⟩ := h.exceptional
  obtain ⟨j,k,l,he|he⟩ := h.last_cases hi
  · exact d.even he
  exact d.uneven he

end Frame

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem noRim : NoRim I := by
  intro a b c s P hr
  obtain ⟨h⟩ := hr.board
  obtain ⟨d⟩ := h.to_frame
  exact d.impossible

/-- Support estimates for unrestricted formulas with at most 22 terms
after exclusion of the four-cell obstruction. -/
theorem caps (hn : Fintype.card I ≤ 22) : CpCaps I :=
  caps_of_noRim noRim hn

end

end Lemmata.MatmulRank23.Ternary.Cp
