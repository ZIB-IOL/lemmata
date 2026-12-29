module

public import Lemmata.SparseEquilibria.Information
public import Lemmata.SparseEquilibria.LogScore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ported from `exploration/verification/Transcript.lean` (namespace `SparseCCE` renamed to `Lemmata.SparseEquilibria.Sparse`).
The statements are unchanged. -/
/-! A finite tree encoded by incidence. An element of V is a history
and its current address. W indexes terminal outcomes, including the list.
The two visit equations are exactly the probabilities of observing each
sign at a visited history and address. -/

open Real Finset
noncomputable section
namespace Lemmata.SparseEquilibria.Sparse
open Lemmata.SparseEquilibria.Info

def signProb (p : ℝ) (σ : Bool) : ℝ := if σ then p else 1-p
def branchProb (onPath σ : Bool) (p : ℝ) : ℝ := if onPath then signProb p σ else 1
def event (b : Bool) : ℝ := if b then 1 else 0

lemma branch_pos {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (b σ : Bool) :
    0 < branchProb b σ p := by
  cases b <;> cases σ <;> simp [branchProb, signProb, hp.1, hp.2]

lemma factor_log (p q : ℝ) (b σ : Bool) :
    log (branchProb b σ p) - log (branchProb b σ q) =
      event (b && σ)*(log p-log q)+event (b && !σ)*(log (1-p)-log (1-q)) := by
  cases b <;> cases σ <;> simp [branchProb, signProb, event]

variable {V W : Type*} [Fintype V] [Fintype W]

theorem path_kl {μ : W → ℝ} {m p q : V → ℝ} (hit sign : W → V → Bool)
    (hp : ∀ v, p v ∈ Set.Ioo (0:ℝ) 1) (hq : ∀ v, q v ∈ Set.Ioo (0:ℝ) 1)
    (plus : ∀ v, ∑ w, μ w * event (hit w v && sign w v) = m v * p v)
    (minus : ∀ v, ∑ w, μ w * event (hit w v && !sign w v) = m v * (1-p v)) :
    (∑ w, μ w * (log (∏ v, branchProb (hit w v) (sign w v) (p v)) -
        log (∏ v, branchProb (hit w v) (sign w v) (q v)))) =
        ∑ v, m v * binaryKL (p v) (q v) := by
  have step (w : W) (u : V → ℝ) (hu : ∀ v, u v ∈ Set.Ioo (0:ℝ) 1) :
      log (∏ v, branchProb (hit w v) (sign w v) (u v)) =
      ∑ v, log (branchProb (hit w v) (sign w v) (u v)) :=
    log_prod (fun v _ => (branch_pos (hu v) _ _).ne')
  simp_rw [fun w => step w p hp, fun w => step w q hq, ← sum_sub_distrib,
      mul_sum, factor_log]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp_rw [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, plus, minus]
  unfold binaryKL
  ring

/-- Plug the shortfall inequalities into the summed unconditional gap. The
symbols U₀ and V₀ are values of independent deviations. -/
theorem accumulated_cost (U V U₀ V₀ h g h₀ g₀ d e L ξ c : ℝ)
    (hc : 0 < c) (gap : U₀ + V₀ - (U + V) ≤ 1)
    (ru : U ≤ h - c*d) (rv : V ≤ g - c*e)
    (lu : h₀ - ξ ≤ U₀) (lv : g₀ - ξ ≤ V₀)
    (rowInfo : h - h₀ ≤ L) (colInfo : g - g₀ ≤ L) :
    d + e ≤ (2*L+1+2*ξ)/c := by
  rw [le_div_iff₀ hc]
  linarith

end Lemmata.SparseEquilibria.Sparse
