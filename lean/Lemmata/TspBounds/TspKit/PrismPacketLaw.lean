module

public import Lemmata.TspBounds.TspKit.PrismPacketProbe

@[expose] public section

namespace Lemmata.TspBounds

/-! A packet can be reweighted by any nonnegative kernel satisfying
the same one-thirty-second sum bound. The exterior connector argument
will only use this interface. -/
noncomputable section
namespace Prism.Strata
open Tensor Real Finset LocalTest
open Typical (Bits)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {l : ℕ}

abbrev Payment (l : ℕ) :=
  Core (Kind l) → Rim (Kind l) → Core Bool → Core Bits → Face → ℝ
def pay (F : Payment l) (a b u) := 𝔼 t, ∑ x, innerLaw a x * F a b t x u

structure Admissible (F : Payment l) : Prop where
  nn : ∀ a b t x u, 0 ≤ F a b t x u
  mean : ∀ a b, (∑ u, outerLaw b u * pay F a b u) ≤ 1/32

lemma Admissible.pay_nn {F : Payment l} (h : Admissible F) (a b u) :
    0 ≤ pay F a b u := expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (innerLaw_nn _ _) (h.nn _ _ _ _ _)

namespace Plan
variable (p : Plan)
def charged : Payment l := fun a b t x u =>
  reduced p.ask a b t x u * p.weight a b (stamp t u) x

lemma normalized (a : Core (Kind l)) (b : Rim (Kind l)) :
    4^5*(∑ u, outerLaw b u * pay p.charged a b u) =
      ∑ d, p.volume a b d * exp (-p.ask a b d) := by
  have he (u t x) : (∑ d, (if stamp t u = d then LocalTest.slice a b u t x * p.weight a b d x else 0) *
        exp (-p.ask a b d)) = outerLaw b u * (innerLaw a x * p.charged a b t x u) := by
    simp [ite_mul,LocalTest.slice,charged,reduced]
    ring
  simp only [volume_eq,mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul,expect_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← expect_sum_comm,pay,mul_expect]
  refine expect_congr rfl fun t _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun x _ => (he u t x).symm

theorem admissible : Admissible (p.charged (l := l)) := by
  refine ⟨fun _ _ _ _ _ => mul_nonneg (reduced_nn _ _ _ _ _ _) (p.weight_pos _ _ _ _).le,
    fun a b => ?_⟩
  have he := (p.normalized a b).trans_le (sum_le_sum (fun d _ => p.rebate a b d))
  norm_num [Signs] at he
  linarith

end Plan
end Prism.Strata
