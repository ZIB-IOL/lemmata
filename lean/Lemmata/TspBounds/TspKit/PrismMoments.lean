module

public import Lemmata.TspBounds.TspKit.PrismEntry

@[expose] public section

namespace Lemmata.TspBounds

/-! The sign product of the three physical letters is fixed by the
five internal signs. Thus only three first moments need to be bounded
for a column sum, even for zero mass. -/
noncomputable section
namespace Prism.Tensor
open Real Finset TspCount LocalTest
open scoped BigOperators
open Typical (spin parity_spin spin_mul)
open Weave (Color)
set_option maxHeartbeats 1300000
def omega (d : Signs) := ∏ j, spin (d j)

lemma abs_omega (d) : |omega d| = 1 := by
  have he (b) : |spin b| = 1 := by cases b <;> norm_num [spin]
  simp [omega,abs_prod,he]

lemma stamp_product (t : Signals) (p : Mask) :
    omega (stamp t (face clear p)) = ∏ i, spin (p i) := by
  let f (z) := spin (signbit t (face clear p) z)
  have he (a) : (∏ b : Bool, f (.inl (a,b))) = -1 := by
    rw [Fintype.prod_bool]
    norm_num [f,signbit,spin_mul]
    cases t a <;> norm_num [spin]
  have hu (c) : f (.inr c) = spin (p c) := by simp [f,signbit,face,clear,signal]
  simp only [omega,stamp,parity_spin]
  rw [← Fintype.prod_prod_type' (fun r c => f (seat.symm (r,c)))]
  change (∏ u, f (seat.symm u)) = _
  rw [Equiv.prod_comp seat.symm f,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [he,hu,prod_const,card_univ,Fintype.card_fin]
  norm_num

lemma entry_support (y : Core ℝ) (d : Signs) (p : Mask) (he : entry y d p ≠ 0) :
    omega d = ∏ i, spin (p i) := by
  by_contra ht
  have ha (t) : stamp t (face clear p) ≠ d := by
    rintro rfl
    exact ht (stamp_product _ _)
  simp [entry,base,ha] at he

def D : ℝ := 0.067
def E (i : Color) : ℝ := if i = 2 then 0.067 else 0.010
def moment (W : Mask → ℝ) (i : Color) := ∑ p, W p * spin (p i)
def sums (W : Mask → ℝ) := ∑ p, W p
def Balanced (W : Mask → ℝ) : Prop :=
  ∀ i, -D * sums W ≤ moment W i ∧ moment W i ≤ E i * sums W

def Boundary : Prop :=
  ∀ y : Core ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → ∀ d, Balanced (entry y d)

def linear (e m : ℝ) := max (e*m) (-D*m)
def correction (e m : ℝ) := 1+linear e m+D*m^2+|m|^3/3

lemma Dpos : 0 ≤ D := by norm_num [D]
lemma nonneg (i) : 0 ≤ E i := by unfold E;split <;> norm_num
lemma below (i) : E i ≤ D := by unfold E D;split <;> norm_num
lemma lin_nn {e : ℝ} (he : 0 ≤ e) (m) : 0 ≤ linear e m := by
  rcases le_total 0 m with h|h
  · exact le_max_of_le_left (mul_nonneg he h)
  exact le_max_of_le_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr Dpos) h)

lemma correction_one {e : ℝ} (he : 0 ≤ e) (m) : 1 ≤ correction e m := by
  unfold correction
  linarith only [lin_nn he m,mul_nonneg Dpos (sq_nonneg m),show 0 ≤ |m|^3 by positivity]

end Prism.Tensor
