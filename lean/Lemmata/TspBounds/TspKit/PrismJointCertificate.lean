module

public import Lemmata.TspBounds.TspKit.PrismJointCorrected
public import Lemmata.TspBounds.TspKit.PrismCertificate

@[expose] public section

namespace Lemmata.TspBounds

/-! A sharper alternative for the same two residual checks. -/
noncomputable section
namespace Prism.Tensor.Joint
open TspKit Real Finset TspCount LocalTest
open scoped BigOperators
open Scalar (Label)
set_option maxHeartbeats 1300000
variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {T : A → ℝ} {U : C → ℝ} {F : A × C → ℝ}

variable {u : ℝ}

structure Witness (u : ℝ) (T : A → ℝ) (U : C → ℝ) (F : A × C → ℝ) (v : Label) where
  l : LogChord.Interval LogChord.inside T (price v)
  r : LogChord.Interval LogChord.outside U (common u v)
  k : Law (A × C)
  left : k.left = l.law
  right : k.right = r.law
  bound : cost u v + k.integrate F ≤ 2/3*log 2 - τ - RowTest.tol

def LabelBound (u : ℝ) (T : A → ℝ) (U : C → ℝ) (F : A × C → ℝ) :=
  ∀ v, Nonempty (Witness u T U F v)

theorem scalar (hb : 0 ≤ u) (hT : ∀ i, allowed (T i)) (hU : ∀ j, bounded (U j))
    (hf : PolynomialBound T U F) (hl : LabelBound u T U F) : Scalar.Inequality := by
  intro I _ _ w
  let W (j) := Classical.choice (hl (w j))
  let p := Law.mix (fun j => (W j).k)
  have he := grid hT hU (y := price ∘ w) (B := common u ∘ w)
    (fun j => price_ok _) (fun j => common_ok u _) (fun j => (W j).l) (fun j => (W j).r)
  have hg := hf p
  have hh : 2/15*mean (price ∘ w) (common u ∘ w) ≤ p.integrate F := by
    refine le_trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2/15)) ?_
    simpa only [p,Law.left_mix,Law.right_mix,Witness.left,Witness.right] using hg
  refine (corrected hb w).trans ((add_le_add le_rfl hh).trans ?_)
  rw [show p.integrate F = 𝔼 j, (W j).k.integrate F from Law.integrate_mix _ _,← expect_add_distrib]
  exact (expect_le_expect (fun j _ => (W j).bound)).trans_eq (Fintype.expect_const _)

/-- This theorem has two explicit estimates after choosing a nonnegative shift and valid grids. -/
theorem of_certificate (hb : 0 ≤ u) (hT : ∀ i, allowed (T i)) (hU : ∀ j, bounded (U j))
    (hf : PolynomialBound T U F) (hl : LabelBound u T U F) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.035011 :=
  Scalar.of_inequality (scalar hb hT hU hf hl)

end Prism.Tensor.Joint
