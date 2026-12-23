module

public import Lemmata.TspBounds.TspKit.PrismMarkedGrowth
public import Lemmata.TspBounds.TspKit.PrismMarkedMoment

@[expose] public section

namespace Lemmata.TspBounds

/-! Absorb all the public tests and the weighted sum simultaneously.
The two binary unions pay for the orientations and the hard inputs. -/
noncomputable section
namespace Prism.Strata.Decay
open TspKit Finset TspCount Real Filter
open scoped BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ} {c : ℝ}

def bound (l n : ℕ) (c : ℝ) :=
  c^(3*n)*(2^n*exp (-RowTest.save)^(4*l*n))

lemma alarm_le {u v : ℝ} (hu : u ≤ 2^n) (hn : 0 ≤ v) (hv : v ≤ c) :
    v^(3*n)*(2*(u * exp (-RowTest.save)^(4*l*n))) ≤ 2*bound l n c := by
  rw [mul_left_comm,bound]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (by positivity)) (pow_nonneg hn _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hv _) (by positivity))

lemma ready_le {r : ℝ} (hr : 0 ≤ r) (hc : r ≤ c) :
    r^(3*n)*exp (-RowTest.save)^(4*l*n) ≤ bound l n c := by
  unfold bound
  exact mul_le_mul (pow_le_pow_left₀ hr hc _)
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) (by positivity)
    (pow_nonneg (hr.trans hc) _)

lemma link_le {r : ℝ} (hr : 0 ≤ r) (hc : r ≤ c) :
    (r*exp (-RowTest.save)^(5*l))^(3*n) ≤ bound l n c := by
  rw [mul_pow,← pow_mul]
  have he : exp (-RowTest.save) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr RowTest.save_pos.le)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (exp_pos _).le he (by
    nlinarith [show 0 ≤ l*n from Nat.zero_le _] : 4*l*n ≤ 5*l*(3*n)))
    (pow_nonneg hr _)).trans (ready_le hr hc)

lemma family_le (h : Fits Link.Grid l c)
    (hu : Test.inflation (Kind l) l n ≤ 2^n)
    (hv : Test.inflation (Painted l) l n ≤ 2^n) :
    familyCost l n ≤ (Fintype.card (Kind l):ℝ)^(3*n)*(6*bound l n c) := by
  unfold familyCost
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : allowance (Kind l) l n ≤ 2*bound l n c := by
    simpa only [one_pow,one_mul,allowance] using alarm_le (l := l) hu zero_le_one h.one
  have hp : (Fintype.card Palette:ℝ)^(3*n)*allowance (Painted l) l n ≤ 2*bound l n c :=
    alarm_le hv (Nat.cast_nonneg _) h.alphabet
  have hr : Link.budget (5*l) n ≤ bound l n c :=
    link_le (by unfold Link.routeExtra Histogram.extra;positivity) h.route
  have ho : perKind l n ≤ bound l n c :=
    ready_le (mul_nonneg (by unfold Short.extra;positivity) (zero_le_one.trans (overhead_one _))) h.count
  refine (add_le_add (add_le_add (add_le_add he hp) hr) ho).trans_eq ?_
  ring

lemma rates (l n : ℕ) (c : ℝ) :
    2^(3*n)*(2^(3*n)*((Fintype.card (Kind l):ℝ)^(3*n)*(6*bound l n c))) =
    6*(2*rate l c)^n := by
  rw [bound,rate,show (2:ℝ)^(3*n) = 8^n by rw [pow_mul];norm_num]
  rw [show (64:ℝ)=8*8 by norm_num]
  simp only [mul_pow,pow_mul]
  ring

theorem fast (h : Fits Link.Grid l c) (hr : rate l c ≤ 1/128) :
    ∀ᶠ n : ℕ in atTop, 2^(3*n)*(2^(3*n)*familyCost l n) < 1/8 := by
  filter_upwards [inflation l (Kind l),inflation l (Painted l),eventually_ge_atTop (1:ℕ)]
    with n hu hv hn
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (family_le h hu hv)
    (by positivity : 0 ≤ (2:ℝ)^(3*n))) (by positivity : 0 ≤ (2:ℝ)^(3*n))).trans_lt ?_
  rw [rates]
  have hc : 0 ≤ c := zero_le_one.trans h.one
  have hp : 0 ≤ 2*rate l c := by unfold rate;positivity
  have hh : 2*rate l c ≤ 1/64 := by linarith only [hr]
  have ht := (pow_le_pow_left₀ hp hh n).trans
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) hn)
  linarith only [ht]

end Prism.Strata.Decay
