module

public import Lemmata.MatmulRank23.Binary.Slice

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code.Full

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} (h : Full a b n Q)

include h

omit [CharP k 2] in
theorem moving_dim (t : k) : finrank k (rows (moving a t)) = 3 := by
  let f := fun i : Axis => b 0 0 * n (i,0)
  have he (i j) : f i ⬝ᵥ moving a t j = if i = j then 1 else 0 := by
    have hh : f i ⬝ᵥ moving a t j = (moving a t j * b 0 0) ⬝ᵥ n (i,0) := by
      simp [f,dotProduct,mul_comm,mul_left_comm,mul_assoc]
    rw [hh]
    simpa [eq_comm] using h.physical t (j,0) (i,0)
  rw [dual_dim he,Fintype.card_fin]

theorem single_kernel {t : k} (ht : t*t ≠ t) {m : I → k} (hm : m ∈ rows (moving a t))
    (hne : m ≠ 0) {w : I → k} (hw : w ∈ rows (vanishing b t) ⊔ Q) (hz : m * w = 0) :
    w ∈ Q := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hm
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hne (by simp [h])
  obtain ⟨v,hv,q,hq,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hv
  have he : (∑ l, c l ^ 2 • moving a (t*t) l) *
      ((∑ j, d j • vanishing b t j) + q) = 0 := by
    rw [← h.square_rows]
    have hs : (∑ l, c l ^ 2 • squared (moving a t) l) = (∑ l, c l • moving a t l)^2 := by
      funext j
      simp only [squared,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
      rw [Fin.sum_univ_three,Fin.sum_univ_three,CharTwo.add_sq,CharTwo.add_sq]
      ring
    rw [hs,pow_two,mul_assoc,hz,mul_zero]
  have hq' (l p) : (moving a (t*t) l * q) ⬝ᵥ n p = 0 := by
    simp [moving,add_mul,add_dotProduct,smul_dotProduct,h.rel _ _ q hq]
  have hd (j) : d j = 0 := by
    have hh := congrArg (· ⬝ᵥ n (i,j)) he
    simp [sum_mul,mul_add,Finset.mul_sum,sum_dotProduct,add_dotProduct,smul_dotProduct,hq',
      h.mixed,ite_and] at hh
    rw [← mul_add,← mul_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (pow_ne_zero _ hi) (CharTwo.add_eq_zero.not.mpr ht.symm))
  simpa [hd] using hq

end Lemmata.MatmulRank23.Binary.Code.Full
