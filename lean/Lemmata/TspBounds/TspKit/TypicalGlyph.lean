module

public import Lemmata.TspBounds.TspKit.TypicalCosh
public import Lemmata.TspBounds.Weave.Board

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Conditional expectation on a row given its three list names.
Even when names agree, the three contacts in this upper estimate are
sampled independently. -/
noncomputable section
namespace Typical
open Real Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color)
variable {k : ℕ}

abbrev Glyph (k : ℕ) := Tag k × Bool × Bool
def glyph (r : Twist k) (p : Long k) (j : Seat k) : Glyph k :=
  (tag r p,word p j,word (remnant r p) j)
def parity (v : Cube Color) := v 0 ^^ v 1 ^^ v 2
def guess (t : Color → Tag k) :=
  tilt (∏ i, fraction (t i).1) (∏ i, fraction (t i).2)
def signRow (a b : Bool) (x : ℝ) :=
  if a = false then exp (-(spin (a ^^ b)*x)) else 0
def rowPay (L : Color → Glyph k) :=
  signRow (parity fun i => (L i).2.1) (parity fun i => (L i).2.2)
    (guess fun i => (L i).1)

lemma rowPay_nn (L : Color → Glyph k) : 0 ≤ rowPay L := by
  unfold rowPay signRow; split <;> positivity

lemma parity_spin (v : Cube Color) :
    spin (parity v) = ∏ i, spin (v i) := by
  rw [parity,spin_mul,spin_mul,Fin.prod_univ_three]

lemma row_expansion (L : Color → Glyph k) :
    rowPay L =
    ((1+∏ i, spin (L i).2.1)*cosh (guess fun i => (L i).1) -
      ((∏ i, spin (L i).2.2)+(∏ i, spin (L i).2.1 * spin (L i).2.2))*
        sinh (guess fun i => (L i).1))/2 := by
  rw [rowPay,signRow,sign_test,parity_spin,parity_spin,prod_mul_distrib]

lemma row_expect (hk : 0 < k) (r : Color → Twist k) (p : Color → Long k) :
    (𝔼 s : Color → Seat k, rowPay fun i => glyph (r i) (p i) (s i)) =
    surprise (∏ i, bias (p i)) (∏ i, bias (remnant (r i) (p i))) / 2 := by
  let : NeZero k := ⟨hk.ne'⟩
  have hp := mean_prod (fun i j => spin (word (p i) j))
  have hr := mean_prod (fun i j => spin (word (remnant (r i) (p i)) j))
  have hz := mean_prod (fun i j => spin (word (p i) j) * spin (word (remnant (r i) (p i)) j))
  simp only [row_expansion,glyph,← expect_div,expect_sub_distrib,← expect_mul,
    expect_add_distrib,Fintype.expect_const,hp,hr,hz]
  simp only [centered,mean_spin hk,prod_const,card_univ,show Fintype.card Color = 3 by simp [Color],
    zero_pow (by decide : (3:ℕ) ≠ 0),add_zero,guess,tag,fraction_count hk,surprise]

lemma row_bound (hk : 0 < k) (r : Color → Twist k) (p : Color → Long k) :
    (𝔼 s : Color → Seat k, rowPay fun i => glyph (r i) (p i) (s i)) ≤
    (1+penalty (∏ i, bias (p i)) (∏ i, bias (remnant (r i) (p i))))/2 := by
  rw [row_expect hk]
  refine div_le_div_of_nonneg_right (surprise_up ?_) (by norm_num)
  have he (i) := tag_bound hk (r i) (p i)
  simp only [tag,fraction_count hk] at he
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  exact fit (fit (he 0) (he 1)) (he 2)

end Typical
