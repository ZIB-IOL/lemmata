module

public import Lemmata.TspBounds.TspKit.PrismPinValue

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior words fix both physical bits and the incident twist.
An inconsistent word has zero weight. Summing short readings and
averaging twists in one exterior list gives its product of K entries. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open scoped BigOperators
open Typical (Row Switch Twists Route Short Shorts Longs Bits Node Arc Seat)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {l n : ℕ}

def gated (t : Bool) (s : Bits) (a b : Letter) :=
  if signal a = t ∧ signal b = !t then weight connector t (read s (a.2,b.2)) else 0
def exterior (t : Arc l → Bool) (s : Arc l → Bits) (v : Seat l → Letter) :=
  ∏ j, gated (t j) (s j) (v (j,false)) (v (j,true))
def scaledExterior (a : Kind l) (t : Arc l → Bool) (s : Arc l → Bits) (v : Seat l → Letter) :=
  (∏ j, ratePair a.x (s j)) * exterior t s v
def couples (a : Kind l) (v : Seat l → Letter) := Balance.couples (Pair.K a.x) v

lemma gated_nn (t s a b) : 0 ≤ gated t s a b := by
  unfold gated; split; exact weight_nn _ _ _;exact le_rfl
lemma exterior_nn (t : Arc l → Bool) (s v) : 0 ≤ exterior t s v :=
  prod_nonneg fun _ _ => gated_nn _ _ _ _
lemma scaledExterior_nn (a : Kind l) (t s v) : 0 ≤ scaledExterior a t s v :=
  mul_nonneg (prod_nonneg fun _ _ => ratePair_nn (Kind.limit a).1 _) (exterior_nn _ _ _)
lemma couples_nn (a : Kind l) (v) : 0 ≤ couples a v :=
  Balance.couples_nn (Pair.K_nn (Kind.limit a).1) _

lemma emitted_cost (t : Bool) (s p : Bits) :
    gated t s (emit t p.1 false) (emit t p.2 true) = weight connector t (read s p) := by
  rw [gated,signal_emit,signal_emit]
  cases t <;> rfl

lemma average_gate (x : ℝ) (a b : Letter) :
    (𝔼 t, ∑ s, ratePair x s * gated t s a b) = Pair.K x a b := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  cases ha : signal a <;> cases hb : signal b <;>
    simp [Pair.K,gated,ha,hb,Pair.single]

theorem average_connector (a : Kind l) (v : Seat l → Letter) :
    (𝔼 t, ∑ s, scaledExterior a t s v) = couples a v := by
  let f (j : Arc l) (t : Bool) (s : Bits) := ratePair a.x s * gated t s (v (j,false)) (v (j,true))
  have he (t : Arc l → Bool) : (∑ s, scaledExterior a t s v) = ∏ j, ∑ s, f j (t j) s := by
    rw [Fintype.prod_sum (fun j => f j (t j))]
    exact sum_congr rfl fun s _ => by rw [scaledExterior,exterior,← prod_mul_distrib]
  simp_rw [he,mean_prod (fun j t => ∑ s, f j t s)]
  exact prod_congr rfl fun j _ => average_gate _ _ _

end Prism
