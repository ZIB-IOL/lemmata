module

public import Lemmata.TspBounds.TspKit.HomogeneousProduct
public import Lemmata.TspBounds.TspKit.FiniteCheck

@[expose] public section

namespace Lemmata.TspBounds

/-! A single test reads every relevant coefficient of a packed inequality.
The degrees of the first two variables determine the index strides. -/
namespace TspKit.Homogeneous
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def unrank (n : ℕ) : Index := (n%47,n/47%11,n/517)
def read (z i : ℕ) := Nat.land (Nat.shiftRight z (Nat.mul bits i)) (base-1)
def ordered (a b : Table) :=
  decide (a.grade = b.grade ∧ a.grade.1 < 47 ∧ a.grade.2.1 < 11 ∧
    a.count < base ∧ b.count < base) &&
    FiniteCheck.every (rank a.grade + 1) (fun i => Nat.ble (read a.code i) (read b.code i))

lemma read_eq (n i : ℕ) : read n i = Radix.digit base i n := by
  change n >>> (bits*i) &&& (2^bits-1) = n / (2^bits)^i % 2^bits
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

lemma rank_mono {i g : Index} (h : i ≤ g) : rank i ≤ rank g := by
  obtain ⟨h0,h1,h2⟩ := h
  unfold rank
  omega

lemma unrank_rank {i g : Index} (h : i ≤ g) (h0 : g.1 < 47) (h1 : g.2.1 < 11) :
    unrank (rank i) = i := by
  obtain ⟨a,b,c⟩ := h
  rw [rank,unrank]
  exact Prod.ext (by dsimp;omega) (Prod.ext (by dsimp;omega) (by dsimp;omega))

noncomputable section
variable {x : Point} {a b : Table} {r s : ℝ}

lemma Holds.eval (h : Holds x a r) (h0 : a.grade.1 < 47) (h1 : a.grade.2.1 < 11)
    (h2 : a.count < base) :
    ∑ i ∈ range (rank a.grade+1), (read a.code i:ℝ)*mon x a.grade (unrank i) = r := by
  obtain ⟨I,_,f,hf,cf,pf,rf⟩ := h
  have hc : (∑ _ : I, 1 : ℕ) < base := by simpa [cf] using h2
  have he : a.code = Radix.collect base (fun j => rank (f j)) (fun _ => 1) := by
    simpa [Radix.collect] using pf.symm
  have hb : 0 < base := pow_pos (by decide : 0 < (2:ℕ)) _
  have hd (i) := Radix.unpack hb i (fun j => rank (f j)) (fun _ => 1) hc
  simp only [he,read_eq,hd,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) rf
  have hj : rank (f j) ∈ range (rank a.grade+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (rank_mono (hf j)))
  simp [hj,unrank_rank (hf j) h0 h1]

theorem Holds.le (h : Holds x a r) (k : Holds x b s) (hx : UnitBox x)
    (t : ordered a b = true) : r ≤ s := by
  rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨he,h0,h1,h2,h3⟩,ht⟩ := t
  rw [← h.eval h0 h1 h2,← k.eval (he ▸ h0) (he ▸ h1) h3,← he]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.ble_eq.mp (FiniteCheck.atNat ht i (mem_range.mp hi)))) (mon_nn hx _ _)

end
end TspKit.Homogeneous
