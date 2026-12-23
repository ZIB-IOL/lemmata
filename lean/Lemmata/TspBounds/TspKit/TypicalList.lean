module

public import Lemmata.TspBounds.TspKit.TypicalBias
public import Lemmata.TspBounds.TspKit.TypicalShuffle

@[expose] public section

namespace Lemmata.TspBounds

/-! A complete one-list estimate. There are only 4k+1 choices of the
first short-independent label. The second tilt is chosen later by
the matching estimate after grouping by the short histograms. -/
noncomputable section
namespace Typical
open Real Finset TspCount TspKit.Shuffle
open scoped BigOperators
variable {k : ℕ}

def levy (r : Twist k) (p : Long k) :=
  |bias p|^3 - eta * bias (remnant r p)^2

def localSum (x : Short k) :=
  𝔼 r, ∑ p, batch x r p * exp (2*(k:ℝ)*levy r p)

def weight (σ : Inner k) (r : Twist k) (x : Short k) (p : Long k) :=
  batch x r p * bank (move σ x)
def part (σ : Inner k) (r : Twist k) (x : Short k) (p : Long k) :=
  weight σ r x p * exp (2*(k:ℝ)*levy r p)

def listSum (σ : Inner k) (r : Twist k) :=
  ∑ x, ∑ p, part σ r x p
def loss (k : ℕ) := (4*(k:ℝ)+1)*(2*(k:ℝ)+1)^6

lemma weight_nn (σ : Inner k) (r : Twist k) (x : Short k) (p : Long k) :
    0 ≤ weight σ r x p := mul_nonneg (batch_nn _ _ _) (bank_nn _)

lemma localSum_eq (σ : Inner k) :
    (𝔼 r, listSum σ r) = ∑ x, localSum x * bank (move σ x) := by
  simp only [listSum,localSum,expect_sum_comm,expect_mul,sum_mul,part,weight]
  exact sum_congr rfl fun x _ => sum_congr rfl fun p _ => expect_congr rfl fun r _ => by ring

lemma localSum_up (hk : 0 < k) :
    ∃ g h : Count k → ℝ, (∀ i, Good (g i) (h i)) ∧ ∀ x : Short k,
      localSum x ≤ ∑ i, spend (g i) (h i) x := by
  choose g h hg hc using fun i : Count k => envelope (fraction_bound i)
  refine ⟨g,h,hg,fun x => ?_⟩
  simp only [localSum,spend,← expect_sum_comm]
  refine expect_le_expect fun r _ => ?_
  rw [sum_comm (s := (univ : Finset (Count k)))]
  refine sum_le_sum fun p _ => ?_
  have hi := hc (count p)
  rw [fraction_count hk] at hi
  refine le_trans ?_ (single_le_sum
    (f := fun i => batch x r p * exp (debit (g i) (h i) r p))
    (fun _ _ => mul_nonneg (batch_nn _ _ _) (exp_pos _).le) (mem_univ (count p)))
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (batch_nn _ _ _)
  exact mul_le_mul_of_nonneg_left (sub_le_sub hi le_rfl) (by positivity)

theorem one_list (hk : 0 < k) :
    (𝔼 σ : Inner k, 𝔼 r, listSum σ r) ≤ loss k * top^k := by
  obtain ⟨g,h,hg,hl⟩ := localSum_up hk
  simp only [localSum_eq]
  refine le_trans (expect_le_expect (s := univ) (fun σ _ =>
    sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_right (hl x)
      (bank_nn (move σ x))))) ?_
  simp only [sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Short k))) (t := (univ : Finset (Count k)))]
  rw [expect_sum_comm]
  refine le_trans (sum_le_sum (fun i _ => shuffle_bound (hg i) hk)) ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one,loss]
  exact le_of_eq (by ring)

end Typical
