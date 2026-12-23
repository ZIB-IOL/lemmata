module

public import Lemmata.TspBounds.TspKit.TypicalSpend

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The two local labels are empirical means of contact and residual signs.
A fixed finite alphabet suffices, even as the number of lists grows. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
variable {k : ℕ}

abbrev Seat (k : ℕ) := Arc k × Bool
abbrev Count (k : ℕ) := Fin (4*k+1)
abbrev Tag (k : ℕ) := Count k × Count k

def word (p : Long k) : Cube (Seat k) := fun j => value (p j.1) j.2
def fraction (q : Count k) : ℝ := 1-2*q.val/(4*(k:ℝ))
lemma seats (k : ℕ) : Fintype.card (Seat k) = 4*k := by simp [Seat,Arc]; ring
def count (p : Long k) : Count k :=
  ⟨ones (word p),Nat.lt_succ_iff.mpr ((ones_le _).trans_eq (seats _))⟩
def tag (r : Twist k) (p : Long k) : Tag k :=
  (count p,count (remnant r p))

lemma spin_sum {I : Type} [Fintype I] (x : Cube I) :
    (∑ i, spin (x i)) = Fintype.card I - 2*↑(ones x) := by
  have he (i : I) : spin (x i) = 1 - 2*(if x i then 1 else 0 : ℝ) := by
    cases h : x i <;> norm_num [spin]
  simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,
    ← sum_filter,ones]

lemma word_sum (p : Long k) : (∑ j, spin (word p j)) = 2 * code p := by
  rw [Fintype.sum_prod_type,code,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [word,value,halfspin]
  ring

lemma fraction_count (hk : 0 < k) (p : Long k) : fraction (count p) = bias p := by
  have h := word_sum p
  rw [spin_sum,seats,Nat.cast_mul,Nat.cast_ofNat] at h
  unfold fraction count bias
  dsimp only
  field_simp
  linarith

lemma mean_spin (_hk : 0 < k) (p : Long k) : (𝔼 j, spin (word p j)) = bias p := by
  rw [Fintype.expect_eq_sum_div_card,seats,word_sum,bias]
  push_cast
  ring

lemma fraction_bound (q : Count k) : |fraction q| ≤ 1 := by
  by_cases hk : k=0
  · subst k; norm_num [fraction]
  have hh : (q.val:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  have hp : 0 < k := Nat.pos_of_ne_zero hk
  unfold fraction
  rw [abs_le]
  constructor
  · field_simp; linarith
  · have : 0 ≤ 2*(q.val:ℝ)/(4*(k:ℝ)) := by positivity
    linarith

lemma spin_mul (a b : Bool) : spin (a ^^ b) = spin a * spin b := by
  cases a <;> cases b <;> norm_num [spin]

lemma spin_sq (a : Bool) : spin a ^ 2 = 1 := by cases a <;> norm_num [spin]

lemma word_remnant (r : Twist k) (p : Long k) (j : Seat k) :
    word (remnant r p) j = (word p j ^^ r j.1 ^^ j.2) := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [word,remnant,residue,value]

lemma centered (r : Twist k) (p : Long k) :
    (𝔼 j, spin (word p j) * spin (word (remnant r p) j)) = 0 := by
  have he (j) : spin (word p j) * spin (word (remnant r p) j) = spin (r j.1)*spin j.2 := by
    rw [word_remnant,spin_mul,spin_mul]
    linear_combination spin (r j.1)*spin j.2*(spin_sq (word p j))
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type]
  simp only [he,Fintype.sum_bool]
  simp [spin]

lemma signed_bound (hk : 0 < k) (p : Long k) (r : Twist k) (a b : Bool) :
    spin a*bias p + spin b*bias (remnant r p) ≤ 1 := by
  let : NeZero k := ⟨hk.ne'⟩
  have he (j) : 0 ≤ 1 - spin a*spin (word p j) - spin b*spin (word (remnant r p) j)
      + spin a*spin b*(spin (word p j)*spin (word (remnant r p) j)) := by
    refine le_trans (b := (1-spin a*spin (word p j))*(1-spin b*spin (word (remnant r p) j))) ?_
      (le_of_eq (by ring))
    exact mul_nonneg (by rw [← spin_mul]; unfold spin; split <;> norm_num)
      (by rw [← spin_mul]; unfold spin; split <;> norm_num)
  have hh := expect_nonneg (s := univ) (fun j _ => he j)
  rw [expect_add_distrib,expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,
    ← mul_expect,← mul_expect,← mul_expect,centered,mean_spin hk,mean_spin hk] at hh
  linarith

lemma tag_bound (hk : 0 < k) (r : Twist k) (p : Long k) :
    |fraction (tag r p).1| + |fraction (tag r p).2| ≤ 1 := by
  have g (t : ℝ) : ∃ a, |t|=spin a*t := by
    rcases le_total 0 t with hh|hh
    · exact ⟨false,by simp [spin,abs_of_nonneg hh]⟩
    exact ⟨true,by simp [spin,abs_of_nonpos hh]⟩
  simp only [tag,fraction_count hk]
  obtain ⟨a,ha⟩ := g (bias p)
  obtain ⟨b,hb⟩ := g (bias (remnant r p))
  rw [ha,hb]
  exact signed_bound hk p r a b

end Typical
