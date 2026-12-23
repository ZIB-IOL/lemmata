module

public import Lemmata.TspBounds.TspKit.PrismCollect

@[expose] public section

namespace Lemmata.TspBounds

/-! One 336-bit slot for every ternary exponent. Integer prices
are still in units of 10^72 at this step. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
def place (s : Powers) := (s 0).val+3*(s 1).val+9*(s 2).val+27*(s 3).val+
  81*(s 4).val+243*(s 5).val
def basic (d : Signs) (q k : Word) :=
  both fun i => both fun j => both fun h =>
    let v := Store.sheet q ![i,j,h]
    Nat.mod (Nat.shiftRight v (256*Cube.place d k)) Tensor.radix
def raw (d : Signs) :=
  sum6 fun q => sum6 fun k =>
    Nat.shiftLeft (basic d q k) (336*place (expo q k))
def width : ℕ := 336
def base : ℕ := 2^336

lemma place_eq (s) : place s = Cube.rank s := (Cube.rank_eq _).symm
lemma place_full : Full place 729 := by
  refine ⟨?_,?_,by simp [Powers,Tri]⟩
  · intro s t h
    exact Cube.distinct (by rw [← place_eq,← place_eq,h])
  intro s
  unfold place
  omega

lemma basic_eq (d q k) : basic d q k = amount d q k := by
  rw [amount,← Equiv.sum_comp Cube.masks]
  have he (p : Mask) : Nat.mod (Nat.shiftRight (Store.sheet q p) (256*Cube.place d k))
      Tensor.radix = integer q (shift (action k) d) p :=
    Cube.lookup_place q k d p
  simp only [basic,both,Fintype.sum_prod_type,Fintype.sum_bool,he]
  rfl

lemma gather (d) (f : Powers → ℕ) :
    (∑ s, coeff d s * f s) = ∑ q, ∑ k, amount d q k * f (expo q k) := by
  have he (t : Powers) (v : ℕ) :
      (∑ s, (if t = s then v else 0)*f s) = v * f t := by
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [coeff,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => he _ _

lemma raw_eq (d) : raw d = collect base place (coeff d) := by
  rw [collect,gather]
  simp only [raw,sum6_eq,basic_eq,base]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
  exact (Nat.shiftLeft_eq _ _).trans (by rw [pow_mul])

lemma coeff_le (d s) : coeff d s ≤ 64*(64*(8*Tensor.radix)) := by
  have he (q k) : amount d q k ≤ 8*Tensor.radix := by
    have hh (p) : integer q (shift (action k) d) p ≤ Tensor.radix := by
      rw [← Store.lookup_eq,Store.lookup,digit]
      exact (Nat.mod_lt _ (by decide : 0 < Tensor.radix)).le
    exact (sum_le_sum (s := univ) (fun p _ => hh p)).trans_eq (by
      rw [sum_const,card_univ,show Fintype.card Mask = 8 by simp [Mask,Rim,Weave.Color],smul_eq_mul])
  have hg (q k) : (if expo q k = s then amount d q k else 0) ≤ 8*Tensor.radix := by
    split;exact he q k;exact Nat.zero_le _
  exact (sum_le_sum (s := univ) (fun q _ => sum_le_sum (s := univ) fun k _ => hg q k)).trans_eq
    (by simp only [sum_const,card_univ,show Fintype.card Word = 64 by simp [Word,Signals,Core],
      smul_eq_mul])

end Prism.Tensor.Pack
