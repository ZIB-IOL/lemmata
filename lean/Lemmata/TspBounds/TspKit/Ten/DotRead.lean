module

public import Lemmata.TspBounds.TspKit.Ten.Carry
public import Lemmata.TspBounds.TspKit.Ten.DotRim
public import Lemmata.TspBounds.TspKit.Ten.DotRows

@[expose] public section

namespace Lemmata.TspBounds

/-! Blocked convolution. Within each exterior column the middle digit
selects exactly equal state indices. The stride prevents overlap with
neighboring middle digits even in the outermost cross terms. -/
namespace Prism.Tensor.Pack.Ten.Dot
open TspKit Finset FiniteCheck Bernstein
open scoped BigOperators
set_option maxHeartbeats 2600000
abbrev Terms := Fin 6 × Fin 5 × K × K × J
def base : ℕ := 2^144
def expn (u : Terms) := u.2.2.1.val + idx u.2.2.2.1.val u.2.2.2.2.val
def wt (i : I) (u : Terms) :=
  let q := xe6.lower i.val u.1.val
  let a := xe6.letter i.val u.1.val
  let x := xe5.lower q u.2.1.val
  let b := xe5.letter q u.2.1.val
  lx x u.2.2.1.val * rim u.2.2.2.1.val a b u.2.2.2.2.val

lemma wt_small (i : I) : ∑ u, wt i u < base := by
  have hw (u : Terms) : wt i u ≤ 2^29*(3*(2*(2*(2^29*2^62)))) :=
    Nat.mul_le_mul (lx_small ..) (rim_small ..)
  apply lt_of_le_of_lt (sum_le_sum fun u _ => hw u)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Terms,K,J,Fintype.card_prod,Fintype.card_fin]
  decide

lemma left_value (x : X) :
    lhs x.val = ∑ k : K, lx x.val k.val * base^k.val := by
  have hh := Nat.beq_eq.mp (atFin lhs_ok x)
  rw [hh,add_eq]
  refine sum_congr rfl fun k _ => ?_
  unfold base
  rw [← pow_mul]
  exact Nat.shiftLeft_eq ..
lemma right_value (a b : A) :
    right a.val b.val = ∑ l : K, ∑ j : J, rim l.val a.val b.val j.val * base^(idx l.val j.val) := by
  have hh := Nat.beq_eq.mp (atFin (FiniteCheck.finish right_ok a) b)
  rw [hh]
  simp only [add_eq]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  unfold base
  rw [← pow_mul]
  exact Nat.shiftLeft_eq ..

lemma packed_value (i : I) : packed i.val = Radix.collect base expn (wt i) := by
  simp only [packed,product,add_eq,Nat.mul_eq,Radix.collect,Fintype.sum_prod_type,expn,wt]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  have hl := left_value (xe5.atRow (xe6.atRow i t) s)
  have hr := right_value (xe6.atLetter i t) (xe5.atLetter (xe6.atRow i t) s)
  simp only [Edge.atRow,Edge.atLetter] at hl hr
  rw [hl,hr,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_add]; ring

lemma key (k l : K) (j r : J) :
    k.val + idx l.val r.val = idx 0 j.val ↔ l = k ∧ r = j := by
  unfold idx
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Fin.ext_iff]
  omega

lemma take_value (i : I) (j : J) : take (packed i.val) j.val = cell i.val j.val := by
  have hh : take (packed i.val) j.val = Radix.digit base (idx 0 j.val) (packed i.val) := by
    change (packed i.val >>> (144*idx 0 j.val)) &&& (2^144-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  rw [hh,packed_value,Radix.unpack (by decide : 0 < base) _ _ _ (wt_small _)]
  simp only [Fintype.sum_prod_type,expn,wt,key,cell,add_eq,Nat.mul_eq]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => sum_congr rfl fun k _ => ?_
  simp [ite_and]

theorem fees : CoversFees := by
  intro i j
  have hh := Nat.ble_eq.mp (atFin (FiniteCheck.finish rows_ok i) j)
  rw [take_value] at hh
  rw [← cell_real]
  exact_mod_cast hh

end Prism.Tensor.Pack.Ten.Dot
