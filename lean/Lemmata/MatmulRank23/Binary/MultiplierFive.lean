module

public import Lemmata.MatmulRank23.Binary.MovingCost
public import Lemmata.MatmulRank23.Binary.SectionBound
public import Lemmata.MatmulRank23.Binary.Separation
public import Lemmata.MatmulRank23.Binary.Ratio

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (h : Full a b n Q)
    (ht : t*t ≠ t)

def Wspace (b : PlaneRows k I) (t : k) (Q : Code k I) := (rows (vanishing b t) ⊔ Q : Code k I)

structure Late (a b : PlaneRows k I) (n : Axis × Axis → I → k) (Q : Code k I) (t : k)
    : Prop extends Full a b n Q where
  regular : t*t ≠ t
  seen : ∀ j, ∃ r i, a r i j ≠ 0
  size : Fintype.card I = 18
  two : finrank k Q = 2
  four : 4 ≤ finrank k (rows (moving a t) * Q)
  large : ∀ x ∈ Q, x ≠ 0 →
    2 ≤ finrank k ((rows (moving a t)).map (LinearMap.mulLeft k x))
  outside : ¬rows (moving a t) * Q ≤ Wspace b t Q

variable (l : Late a b n Q t)
include l

theorem Late.exact [Infinite k] :
    perp (rows n) / rows (moving a t) = Wspace b t Q := by
  have hh := l.estimate l.regular l.seen
  have h1 := l.four
  have h2 := l.two
  have h3 := l.size
  symm
  apply Submodule.eq_of_le_of_finrank_le (l.tangent t).le_J
  rw [l.second_dim]
  omega

omit [CharP k 2] in
theorem Late.Wdim : finrank k (Wspace b t Q) = 5 :=
  (l.second_dim t).trans (by rw [l.two])

theorem Late.qmul : rows (moving a t) * Q ≤ perp (rows n) := by
  intro x hx y hy
  change y ⬝ᵥ x = 0
  exact (dotProduct_comm _ _).trans ((l.tangent t).orth hy _
    (prod_mono le_rfl (l.tangent t).extra hx))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [Fintype I] {M Q : Code k I} {x : I → k}

omit [Fintype I] in
theorem map_multiple (M : Code k I) (x : I → k) :
    M * Submodule.span k {x} = M.map (LinearMap.mulLeft k x) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro w hw y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c • w,M.smul_mem _ hw,by simp [mul_comm]⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [mul_comm]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self x) hw

theorem two_square_dim (hq : finrank k Q = 2) (hx : x ∈ Q)
    (he : M.map (LinearMap.mulLeft k x) = Q) : finrank k (M * Q) ≤ 3 := by
  have hn : x ≠ 0 := by
    intro h
    rw [← he,h] at hq
    rw [show LinearMap.mulLeft k (0 : I → k) = 0 by ext; simp,Submodule.map_zero,finrank_bot] at hq; omega
  let L := Submodule.span k {x}
  have hl : L ≤ Q := Submodule.span_le.mpr $ Set.singleton_subset_iff.mpr hx
  have hlt : L < Q := lt_of_le_of_ne hl fun h => by
    rw [← h,show finrank k L = 1 from finrank_span_singleton hn] at hq
    omega
  obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset hlt
  obtain ⟨m,hm,rfl⟩ := he.ge hy
  let D := Q.map (LinearMap.mulLeft k m)
  change x * m ∈ Q at hy
  have heq : L ⊔ Submodule.span k {x*m} = Q := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)))
    have hh := Submodule.finrank_lt_finrank_of_lt
      (show L < L ⊔ Submodule.span k {x*m} from lt_of_le_not_ge le_sup_left
        (fun h => hy' (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))))
    rw [show finrank k L = 1 from finrank_span_singleton hn] at hh
    omega
  have hh : M * Q ≤ Q ⊔ D := by
    rw [← heq,Submodule.mul_sup,map_multiple,map_multiple,heq,he]
    apply sup_le le_sup_left
    rintro _ ⟨w,hw,rfl⟩
    exact Submodule.mem_sup_right (show (x*m)*w ∈ D from ⟨x*w,he.le ⟨w,hw,rfl⟩,by simp [mul_assoc,mul_left_comm]⟩)
  have hi : L.map (LinearMap.mulLeft k m) ≤ Q ⊓ D := by
    refine le_inf ?_ (Submodule.map_mono hl)
    rw [Submodule.map_span,Set.image_singleton]
    exact Submodule.span_le.mpr $ Set.singleton_subset_iff.mpr (by simpa [mul_comm] using hy)
  have hne : (Q ⊓ D : Code k I) ≠ ⊥ := by
    intro hz
    have := hi (show m*x ∈ L.map (LinearMap.mulLeft k m) from
      ⟨x,Submodule.mem_span_singleton_self _,rfl⟩)
    rw [hz,Submodule.mem_bot] at this
    exact hy' (by simp [mul_comm x m,this])
  have := Submodule.finrank_mono hh
  have := Submodule.finrank_sup_add_finrank_inf_eq Q D
  have : finrank k D ≤ finrank k Q := Submodule.finrank_map_le _ _
  have := Submodule.finrank_eq_zero.not.mpr hne
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (l : Late a b n Q t)
include l

theorem Late.injects {x : I → k} (hx : x ∈ Q) (hx' : x ≠ 0)
    (hz : x ∈ Wspace b t Q / rows (moving a t)) :
    finrank k ((rows (moving a t)).map (LinearMap.mulLeft k x)) = 3 := by
  let M := rows (moving a t)
  let L := LinearMap.mulLeft k x
  have he : M ⊓ LinearMap.ker L = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro m hm he
    by_contra hn
    have hh : M.map L ≤ Q := by
      rintro _ ⟨y,hy,rfl⟩
      change x*y ∈ Q
      rw [mul_comm]
      apply l.single_kernel l.regular hm hn (mem_div.mp hz _ hy)
      rw [mul_left_comm,mul_comm m]
      change x * m = 0 at he
      rw [he,mul_zero]
    have hq := l.two
    have hl := l.large x hx hx'
    have h2 := two_square_dim hq hx (Submodule.eq_of_le_of_finrank_le hh (by
      exact hq.le.trans hl))
    have h4 : 4 ≤ finrank k (M * Q) := l.four
    omega
  have hh := map_dim M L
  rw [he,finrank_bot,Nat.add_zero,show finrank k M = 3 from l.moving_dim t] at hh
  exact hh

theorem Late.small_meet :
    let M := rows (moving a t)
    let Z := Wspace b t Q / M
    finrank k (M * (Z ⊓ Q : Code k I)) = 3 * finrank k (Z ⊓ Q : Code k I) := by
  intro M Z
  let T := (Z ⊓ Q : Code k I)
  have he : T < Q := by
    refine lt_of_le_not_ge inf_le_right fun hh => l.outside ?_
    exact (prod_mono le_rfl (hh.trans inf_le_left)).trans (mul_div_le _ _)
  have hl := Submodule.finrank_lt_finrank_of_lt he
  rw [l.two] at hl
  change finrank k (M * T) = 3 * finrank k T
  by_cases hh : T = ⊥
  · have hh' : M * T = ⊥ := eq_bot_iff.mpr (Submodule.mul_le.mpr (fun x _ y hy => by rw [hh,Submodule.mem_bot] at hy; simp [hy]))
    rw [hh',hh,finrank_bot,mul_zero]
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  have ht : T = Submodule.span k {x} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    rw [finrank_span_singleton hx']
    omega
  rw [ht,map_multiple,finrank_span_singleton hx',mul_one]
  exact l.injects hx.2 hx' hx.1

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (l : Late a b n Q t)
include l

theorem Late.zdim [Infinite k] :
    finrank k (Wspace b t Q / rows (moving a t) : Code k I) ≤ 1 := by
  let m := moving a t
  let M := rows m
  let W := Wspace b t Q
  let Z := W / M
  let J := perp (rows n) / rows (squared m)
  have hj : finrank k J = 5 := (squared_J m l.binary).trans
    ((congrArg (fun S : Code k I => finrank k S) l.exact).trans l.Wdim)
  have hq : Q ≤ J := by
    unfold J m
    rw [l.square_rows]
    exact le_sup_right.trans (l.tangent _).le_J
  have hz : Z ≤ J := by
    unfold Z W
    rw [← l.exact]
    exact div_twice_le _ _
  have hs : rows n ⊓ perp (M * J) = ⊥ := by
    unfold J M m
    rw [l.square_rows]
    exact l.separation l.regular
  have hl := mixed_lower hq l.qmul hs
  rw [l.first_dim] at hl
  have hu := product_growth m (sup_le hz hq)
  rw [Fintype.card_fin] at hu
  have hm : M * (Z ⊔ Q : Code k I) ≤ W ⊔ M * Q := by
    rw [Submodule.mul_sup]
    exact sup_le_sup (mul_div_le _ _) le_rfl
  have ht : M * (Z ⊓ Q : Code k I) ≤ W ⊓ M * Q := by
    exact le_inf ((prod_mono le_rfl inf_le_left).trans (mul_div_le _ _))
      (prod_mono le_rfl inf_le_right)
  have hh := Submodule.finrank_mono ht
  have he : finrank k (M * (Z ⊓ Q : Code k I)) = 3 * finrank k (Z ⊓ Q : Code k I) := l.small_meet
  have h1 := Submodule.finrank_mono hm
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (M * Q)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq Z Q
  have h4 : finrank k W = 5 := l.Wdim
  have h5 := l.two
  change 9 + finrank k (M * Q) ≤ finrank k (M * J) at hl
  change finrank k (M * J) + 3 * finrank k (Z ⊔ Q : Code k I) ≤
    finrank k (M * (Z ⊔ Q : Code k I)) + 3 * finrank k J at hu
  change finrank k Z ≤ 1
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (l : Late a b n Q t)
include l

/-- With four projected relations the multiplier inequalities are sharp. -/
theorem Late.equality [Infinite k] :
    let M := rows (moving a t)
    let N := rows n
    let W := Wspace b t Q
    finrank k (M * Q) = 4 ∧ finrank k (N / M : Code k I) = 5 ∧
    finrank k (M * (N / M)) = 5 ∧ M * W = perp N := by
  intro M N W
  have hc := l.covers l.regular l.seen
  obtain ⟨hl,hh,hu⟩ := (l.tangent t).chain hc.everywhere
  rw [l.kernel,finrank_bot] at hh
  have hd := three_bound hc (N := N) (H := W) l.exact.ge
  have hw : finrank k W = 5 := l.Wdim
  have hn : finrank k N = 9 := l.first_dim
  have hz : finrank k (W / M : Code k I) ≤ 1 := l.zdim
  have hs := l.size
  have hp := perp_dim N
  have h4 : 4 ≤ finrank k (M * Q) := l.four
  change finrank k (N / M : Code k I) ≤ finrank k (M * (N / M)) at hl
  change finrank k (M * (N / M)) + finrank k (M * Q) ≤ 0 + finrank k (M * W) at hh
  change finrank k (M * W) + finrank k N ≤ _ at hu
  change 3 * (finrank k N + finrank k W) ≤ 2 * Fintype.card I +
      finrank k (N / M : Code k I) + finrank k (W / M : Code k I) at hd
  refine ⟨by omega,by omega,by omega,Submodule.eq_of_le_of_finrank_le ?_ (by omega)⟩
  intro x hx y hy
  exact (dotProduct_comm _ _).trans ((l.tangent t).orth hy _ hx)

theorem Late.select [Infinite k] [DecidableEq I] (s : Finset I)
    (hs : ∀ i ∉ s, ∃ m ∈ rows (moving a t), m i ≠ 0 ∧ ∀ j ∈ s, m j = 0) :
    Preserves (rows (moving a t) * (rows n / rows (moving a t))) (indicator k s) := by
  obtain ⟨u,hu,hn⟩ := (l.covers l.regular l.seen).everywhere
  obtain ⟨_,h1,h2,_⟩ := l.equality
  exact (ratio_cut hu hn (h2.trans h1.symm) s hs).2

end Lemmata.MatmulRank23.Binary.Code
