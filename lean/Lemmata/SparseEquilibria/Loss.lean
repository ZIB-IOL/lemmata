module

public import Lemmata.SparseEquilibria.Mixture
public import Lemmata.SparseEquilibria.ScoreLines

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Soundness: the loss bound `eq:loss` (`app:exchange`, soundness and decoding)

A strategy of either player, in own-first notation, is a bundle `Strat` of an action law `a`, a
scorer `S` next to it (score vector `S.x`, `t`, `h`, `d`) and implemented scores `I` (`Impl`,
at most the exact scores). The payoff of `σ` against `τ` is `⟨U_impl(σ), τ.a⟩_{m̄}`
(`payoff`); the row player's payoff is `u(x, y) = payoff (row x) (col y)` and the column
player's `v(x, y) = payoff (col y) (row x)`.

* `pairing_mix`: `⟨V, Σ_y w_y b_y⟩ = Σ_y w_y ⟨V, b_y⟩` (the law of the mixture is the mixture);
* `condCol_mean`: `Σ_x p_X(x) b^{[x]} = b^0` as laws;
* `ent_comp`: `E Ent(b^{[X]}) − Ent(b^0) = E KL(b^{[X]} ‖ b^0)` (from `entropy_gap`), hence
  `ent_budget`: `≤ I(X;Y)` (`info_budget`);
* `Joint.swap`, `condRow`/`avgRow`: the same for the column player (`a^{[y]}`, `a^0`);
* `eq_loss`: if deviations `σ`, `τ` attain `eq:lower` against `b^0`, `a^0` and the two regrets
  at them sum to at most `γ`, then
  `c (E_X E_{a^X,b^{[X]}} Σ_v ℓ_{1v} + E_Y E_{b^Y,a^{[Y]}} Σ_v ℓ_{2v}) ≤ 2 I(X;Y) + γ + 2η₀`;
  with `γ = 1` (`gap ≤ 1`) this is `eq:loss`, `C_L = (2L + 1 + 2η₀)/c` (`eq_loss_paper`).

`ℓ_{1v}` is the loss of the row scorer at the opposing field of `b^{[X]}` (the manuscript's
`J y^{[X]}_v`), `ℓ_{2v}` that of the column scorer at the field of `a^{[Y]}` (`x^{[Y]}_v`).
The deviations are constructed in `Deviation.lean`.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

variable {n H : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]

/-- The pairing is linear under mixtures of the opposing law. -/
theorem pairing_mix (V : Addr n H → Table H → ℝ) (b : Y → ActionLaw n H) (w : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) :
    pairing V (ActionLaw.mix b w hw hs) = ∑ y, w y * pairing V (b y) := by
  unfold pairing avg
  simp only [ActionLaw.mix]
  have e (ι : Addr n H) : ∑ φ, (∑ y, w y * (b y).law ι φ) * V ι φ =
      ∑ y, w y * ∑ φ, (b y).law ι φ * V ι φ := by
    simp_rw [sum_mul, mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [Finset.sum_comm, sum_div]
  exact Finset.sum_congr rfl fun y _ => by rw [← mul_sum, mul_div_assoc]

namespace Joint
variable (J : Joint X Y)

/-- The transposed joint law (the column player's view). -/
def swap : Joint Y X where
  μ y x := J.μ x y
  nonneg y x := J.nonneg x y
  total := by rw [Finset.sum_comm]; exact J.total
  posX y := J.posY y
  posY x := J.posX x

lemma swap_pX (y : Y) : J.swap.pX y = J.pY y := rfl
lemma swap_pY (x : X) : J.swap.pY x = J.pX x := rfl

lemma swap_mutualInfo : J.swap.mutualInfo = J.mutualInfo := by
  unfold mutualInfo
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [swap_pX, swap_pY]
  rw [mul_comm]
  rfl

end Joint

/-- `a^{[y]} = E[a^X | Y = y]`. -/
def condRow (J : Joint X Y) (a : X → ActionLaw n H) (y : Y) : ActionLaw n H := condCol J.swap a y

/-- `a^0 = E a^X`. -/
def avgRow (J : Joint X Y) (a : X → ActionLaw n H) : ActionLaw n H := avgCol J.swap a

/-- `Σ_x p_X(x) b^{[x]} = b^0` as laws. -/
theorem condCol_mean (J : Joint X Y) (b : Y → ActionLaw n H) (ι : Addr n H) (φ : Table H) :
    ∑ x, J.pX x * (condCol J b x).law ι φ = (avgCol J b).law ι φ := by
  simp only [condCol, avgCol, ActionLaw.mix]
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Joint.pY
  rw [sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : J.pX x ≠ 0 := (J.posX x).ne'
  field_simp

/-- The compensation identity: `E Ent(b^{[X]}) − Ent(b^0) = E KL(b^{[X]} ‖ b^0)`. -/
theorem ent_comp (J : Joint X Y) (b : Y → ActionLaw n H) :
    (∑ x, J.pX x * KLlaw (condCol J b x) (uniformLaw n H)) - KLlaw (avgCol J b) (uniformLaw n H) =
      ∑ x, J.pX x * KLlaw (condCol J b x) (avgCol J b) := by
  unfold KLlaw avg
  have hι (ι : Addr n H) := entropy_gap (r := fun x => (condCol J b x).law ι) (p := J.pX)
    (q := (avgCol J b).law ι) (u := (uniformLaw n H).law ι)
    (fun φ => by unfold push; exact condCol_mean J b ι φ)
  simp_rw [mul_div_assoc', ← sum_div, ← sub_div, mul_sum]
  congr 1
  rw [Finset.sum_comm, ← sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← hι ι]

/-- `E Ent(b^{[X]}) − Ent(b^0) ≤ I(X;Y)`. -/
theorem ent_budget (J : Joint X Y) (b : Y → ActionLaw n H) (hn : 0 < n) :
    (∑ x, J.pX x * KLlaw (condCol J b x) (uniformLaw n H)) - KLlaw (avgCol J b) (uniformLaw n H) ≤
      J.mutualInfo := by
  rw [ent_comp]; exact info_budget J b hn

/-- A strategy of either player in own-first notation. -/
structure Strat (n H : ℕ) where
  a : ActionLaw n H
  S : Scorer a
  I : Impl S

/-- The payoff of `σ` against `τ`: `⟨U_impl(σ), τ.a⟩_{m̄}`. -/
def payoff (σ τ : Strat n H) : ℝ := pairing (Uimpl σ.I) τ.a

/-- The row player's actual expected payoff is the conditional pairing. -/
theorem row_actual (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H) :
    ∑ x, ∑ y, J.μ x y * payoff (row x) (col y) =
      ∑ x, J.pX x * pairing (Uimpl (row x).I) (condCol J (fun y => (col y).a) x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [condCol, pairing_mix, mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := (J.posX x).ne'
  unfold payoff Joint.pX at *
  field_simp

/-- The row player's expected payoff when deviating to `σ`: the pairing against `b^0`. -/
theorem row_dev (J : Joint X Y) (σ : Strat n H) (col : Y → Strat n H) :
    ∑ y, J.pY y * payoff σ (col y) = pairing (Uimpl σ.I) (avgCol J (fun y => (col y).a)) := by
  rw [avgCol, pairing_mix]; rfl

/-- The row player's loss bound: `c E_X E Σ_v ℓ_{1v} ≤ R₁ + I(X;Y) + η₀`, where
`R₁ = ⟨U_impl(σ), b^0⟩ − E u(X, Y)` is the regret at a deviation `σ` attaining `eq:lower`. -/
theorem row_loss (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H) (hn : 0 < n)
    (σ : Strat n H)
    (hσ : KLlaw (avgCol J (fun y => (col y).a)) (uniformLaw n H) - eta0 ≤
      pairing (Uimpl σ.I) (avgCol J (fun y => (col y).a))) :
    cS * ∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x)) ≤
      (∑ y, J.pY y * payoff σ (col y) - ∑ x, ∑ y, J.μ x y * payoff (row x) (col y)) +
        J.mutualInfo + eta0 := by
  set b : Y → ActionLaw n H := fun y => (col y).a
  rw [row_dev, row_actual]
  have hup : ∑ x, J.pX x * pairing (Uimpl (row x).I) (condCol J b x) ≤
      ∑ x, J.pX x * (KLlaw (condCol J b x) (uniformLaw n H) -
        cS * visits (row x).a (condCol J b x) (lossField (row x).S (condCol J b x))) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (upper_impl (row x).I _) (J.posX x).le
  have e : ∑ x, J.pX x * (KLlaw (condCol J b x) (uniformLaw n H) -
      cS * visits (row x).a (condCol J b x) (lossField (row x).S (condCol J b x))) =
      ∑ x, J.pX x * KLlaw (condCol J b x) (uniformLaw n H) -
        cS * ∑ x, J.pX x * visits (row x).a (condCol J b x) (lossField (row x).S (condCol J b x)) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hb := ent_budget J b hn
  linarith

/-- The column player's actual payoff, from the column's side. -/
theorem col_actual (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H) :
    ∑ x, ∑ y, J.μ x y * payoff (col y) (row x) =
      ∑ y, ∑ x, J.swap.μ y x * payoff (col y) (row x) := Finset.sum_comm

/-- `eq:loss` with a general bound `γ` on the sum of the two regrets at deviations `σ`, `τ`
attaining `eq:lower` against `b^0` and `a^0`. -/
theorem eq_loss (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H) (hn : 0 < n)
    (σ τ : Strat n H) {γ : ℝ}
    (hσ : KLlaw (avgCol J (fun y => (col y).a)) (uniformLaw n H) - eta0 ≤
      pairing (Uimpl σ.I) (avgCol J (fun y => (col y).a)))
    (hτ : KLlaw (avgRow J (fun x => (row x).a)) (uniformLaw n H) - eta0 ≤
      pairing (Uimpl τ.I) (avgRow J (fun x => (row x).a)))
    (hgap : (∑ y, J.pY y * payoff σ (col y)) + (∑ x, J.pX x * payoff τ (row x)) -
      ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ γ) :
    cS * ((∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x))) +
      ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
        (lossField (col y).S (condRow J (fun x => (row x).a) y))) ≤
      2 * J.mutualInfo + γ + 2 * eta0 := by
  have h1 := row_loss J row col hn σ hσ
  have h2 := row_loss J.swap col row hn τ hτ
  rw [J.swap_mutualInfo] at h2
  have hsplit : ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) =
      ∑ x, ∑ y, J.μ x y * payoff (row x) (col y) + ∑ x, ∑ y, J.μ x y * payoff (col y) (row x) := by
    rw [← sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← sum_add_distrib]; simp_rw [mul_add]
  rw [col_actual] at hsplit
  simp only [Joint.swap_pY] at h2
  change cS * ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
      (lossField (col y).S (condRow J (fun x => (row x).a) y)) ≤ _ at h2
  rw [mul_add]
  linarith

/-- `eq:loss` as in the manuscript: `gap ≤ 1` gives
`E Σ_v (ℓ_{1v} + ℓ_{2v}) ≤ C_L = (2L + 1 + 2η₀)/c` whenever `I(X;Y) ≤ L`. -/
theorem eq_loss_paper (J : Joint X Y) (row : X → Strat n H) (col : Y → Strat n H) (hn : 0 < n)
    (σ τ : Strat n H) {L : ℝ} (hL : J.mutualInfo ≤ L)
    (hσ : KLlaw (avgCol J (fun y => (col y).a)) (uniformLaw n H) - eta0 ≤
      pairing (Uimpl σ.I) (avgCol J (fun y => (col y).a)))
    (hτ : KLlaw (avgRow J (fun x => (row x).a)) (uniformLaw n H) - eta0 ≤
      pairing (Uimpl τ.I) (avgRow J (fun x => (row x).a)))
    (hgap : (∑ y, J.pY y * payoff σ (col y)) + (∑ x, J.pX x * payoff τ (row x)) -
      ∑ x, ∑ y, J.μ x y * (payoff (row x) (col y) + payoff (col y) (row x)) ≤ 1) :
    (∑ x, J.pX x * visits (row x).a (condCol J (fun y => (col y).a) x)
        (lossField (row x).S (condCol J (fun y => (col y).a) x))) +
      ∑ y, J.pY y * visits (col y).a (condRow J (fun x => (row x).a) y)
        (lossField (col y).S (condRow J (fun x => (row x).a) y)) ≤
      (2 * L + 1 + 2 * eta0) / cS := by
  have h := eq_loss J row col hn σ τ hσ hτ hgap
  rw [le_div_iff₀ (by unfold cS; norm_num)]
  linarith

end Lemmata.SparseEquilibria.Exchange
