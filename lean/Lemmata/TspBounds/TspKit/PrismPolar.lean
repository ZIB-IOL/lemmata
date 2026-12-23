module

public import Lemmata.TspBounds.TspKit.PrismTangentTable
public import Lemmata.TspBounds.TspKit.PrismJointCertificate

@[expose] public section

namespace Lemmata.TspBounds

/-! No optimization or differentiation is required in the formal
argument. Two tables of finite decisions suffice for the polynomial. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit TspCount Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

def margin : ℝ := 686/100000000
def priceTable (v : A × C) := line v + due v.1 v.2 + margin
def s : ℝ := 86/100000

lemma allowance : adjustment + 2*matrixError + coeffError + gap = margin := by
  norm_num [adjustment,matrixError,coeffError,gap,margin]

theorem polynomial_bound {W D} (h : Aligned W) (e : Valid D) :
    PolynomialBound T U priceTable := by
  intro k
  have he := table_le e k (h.normal _ _)
  have hc := h.bound k.left k.right
  unfold priceTable
  rw [Law.integrate_add,Law.integrate_add,Law.const_integrate]
  change _ ≤ k.integrate line + dueMean k + margin
  linarith only [he,hc,allowance]

def Remaining := Joint.LabelBound s T U priceTable

theorem of_label {W D} (h : Aligned W) (e : Valid D) (hl : Remaining) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.035011 :=
  Joint.of_certificate (by norm_num [s] : 0 ≤ s) T_ok U_ok (polynomial_bound h e) hl

end Prism.Tensor.Pack.Quad
