module

public import Lemmata.TspBounds.TspKit.PrismPrices

@[expose] public section

namespace Lemmata.TspBounds

/-! Final price and logarithmic margins of the prism. The arithmetic
below is separate from the certificate of the packet polynomial. -/
noncomputable section
namespace Prism

def size : ℕ := 2^26
def cutoff : ℕ := 10^8
def side : ℕ := 4932 * size
def F : ℝ := ((144912:ℝ)*size+177044)/10
def τ : ℝ := 0.50736
def ratio : ℝ := 1.035011
def yes : ℝ := F + 1/2 + 6*side/(cutoff:ℝ) + 2
def no : ℝ := F + 1000*size*τ - side/(10^7:ℝ)

theorem bypass : 3212*(size+2)+907*size ≤ side := by decide +kernel

theorem budgets : ratio * yes < no := by
  norm_num [ratio,yes,no,F,size,cutoff,side,τ]

theorem gap {M : ℝ} (hm : 10^7 ≤ M) :
    ratio * (M*(F+1/2+6*side/(cutoff:ℝ))+2*M) <
      M*(F+1000*size*τ) - side := by
  have hp := mul_lt_mul_of_pos_left budgets (show 0 < M by linarith)
  unfold yes no at hp
  have hh : (side:ℝ) ≤ M*(side/(10^7:ℝ)) := by
    have := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ side by positivity)
    linarith
  linarith

def scale : ℝ := 4320*10^10

theorem roundoff :
    (17*9 + 8*(30*(4*7+20)))/scale < 0.00000001 := by norm_num [scale]

theorem reserve :
    τ + 0.00001 + 0.000002 + 0.000001 + 0.00000001 + 8*0.000001 <
      0.035*14.4912 + 0.000190 := by norm_num [τ]

end Prism
