module

public import Lemmata.TspBounds.Weave.Spread

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The twist derivative is onto. Apply the conditional uniformity
criterion exactly as in Weighted.Uniform. -/
noncomputable section
namespace Weave
open Finset TspCount FixedHost.Rank
open TspWeighted (conditional)
variable {l n : ℕ}

theorem onto : Function.Surjective (dTwist (l := l) (n := n)) := by
  intro t
  refine ⟨Sum.elim (fun _ => false) t,?_⟩
  funext j
  exact Bool.false_xor _

lemma no_test {w : Wiring l n} {A : Finset (Switch l n)} (h : EqualSigns w A ∅) : A = ∅ := by
  by_contra ha
  have he (t : Twists l n) : chi A t = 1 := by
    obtain ⟨δ,rfl⟩ := onto t
    exact (h δ).trans (chi_empty _)
  have := cube_uniform A.card A ha le_rfl
  simp [he] at this

theorem uniform {w : Wiring l n} {d : ℕ} (h : IndependentTo (labels (label w)) (loss l * d)) :
    Nonempty (Clean w) ∧ UniformTo (fun y : Clean w => twist y.val) d := by
  apply conditional twist_shift (check_shift w)
  intro A S ha he
  change EqualSigns w A S at he
  have hs : S = ∅ := by
    by_contra hs
    obtain ⟨v,hv⟩ := h S hs (he.size.trans (Nat.mul_le_mul_left _ ha))
    exact he.list v hv
  subst S
  exact ⟨no_test he,rfl⟩

end Weave
