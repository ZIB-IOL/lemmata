module

public import Lemmata.MatmulRank23.Binary.SectionBound

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I A : Type} [Field k] [CharP k 2]

theorem square_mem {m : A → I → k} {x : I → k} (hx : x ∈ rows m) :
    x * x ∈ rows (squared m) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact row_mem (squared m) i
  | zero => simp
  | add x y _ _ hx hy =>
    have he : (x+y)*(x+y) = x*x + y*y := by
      funext i
      simp only [Pi.mul_apply, Pi.add_apply, ← pow_two, Pi.pow_apply, CharTwo.add_sq]
    rw [he]
    exact Submodule.add_mem _ hx hy
  | smul t x _ hx =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ t (Submodule.smul_mem _ t hx)

variable [Fintype I]

omit [CharP k 2] in
theorem saturated {M Q : Code k I} {u : I → k} (hu : u ∈ M) (hn : ∀ i, u i ≠ 0)
    (hd : finrank k (M * Q) = finrank k Q) :
    ∀ x ∈ M * Q, ∃ q ∈ Q, u * q = x := by
  let f := (LinearMap.mulLeft k u).domRestrict Q
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => mul_left_cancel₀ (hn i) (congrFun he i))
  have hl : LinearMap.range f ≤ M * Q := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mul_mem_mul hu x.property
  have he := Submodule.eq_of_le_of_finrank_eq hl ((finrank_range_of_inj hf).trans hd.symm)
  intro x hx
  obtain ⟨q,hq⟩ := he.ge hx
  exact ⟨q,q.property,hq⟩

theorem product_in_div [Infinite k] {m : A → I → k} {Q N : Code k I}
    (hm : Covers m) (hd : finrank k (rows m * Q) = finrank k Q)
    (hq : Q ≤ N / rows (squared m)) : rows m * Q ≤ N / rows m := by
  obtain ⟨u,hu,hn⟩ := hm.everywhere
  intro x hx
  obtain ⟨q,hq',rfl⟩ := saturated hu hn hd x hx
  rw [mem_div]
  intro y hy
  obtain ⟨r,hr,he⟩ := saturated hu hn hd _ (Submodule.mul_mem_mul hy hq')
  rw [mul_left_comm y u, ← he, ← mul_assoc]
  exact mem_div.mp (hq hr) _ (square_mem hu)

namespace Full
variable {a b : PlaneRows k I} {n : Axis × Axis → I → k} {Q : Code k I}
    (h : Full a b n Q)
include h

theorem tight [Infinite k] {t : k} (ht : t*t ≠ t)
    (ha : ∀ j, ∃ r i, a r i j ≠ 0) (he : Fintype.card I = 15 + finrank k Q) :
    rows (moving a t) * Q ≤ rows (vanishing b t) ⊔ Q := by
  have hh := (h.estimate ht ha).2
  have hl := mul_dim Q (h.covers ht ha).everywhere
  have hw := (h.tangent t).le_J
  have hd := Submodule.finrank_mono hw
  rw [h.second_dim] at hd
  have heq : rows (vanishing b t) ⊔ Q = perp (rows n) / rows (moving a t) := by
    apply Submodule.eq_of_le_of_finrank_eq hw
    rw [h.second_dim]
    omega
  rw [heq]
  apply product_in_div (h.covers ht ha) (by omega)
  rw [h.square_rows]
  exact le_sup_right.trans (h.tangent _).le_J

end Full
end Lemmata.MatmulRank23.Binary.Code
