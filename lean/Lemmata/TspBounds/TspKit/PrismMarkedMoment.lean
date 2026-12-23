module

public import Lemmata.TspBounds.TspKit.PrismMarkedPrice
public import Lemmata.TspBounds.TspKit.PrismGainSelection

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Detect a cheap witness after choosing one plan for each population.
A simultaneous test or a term of the weighted sum pays for it. -/
noncomputable section
namespace Prism.Strata
open TspKit Finset TspCount LocalTest Real
open Typical (Row Switch Twists Route Shorts Longs Bits Node Arc Seat pass decode lift halfspin)
open Weave (Color Name name_card)
open scoped BigOperators Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {l n : ℕ}
open TspWeighted (valid)
open FixedHost.Rank (Cube)
open Gain (HardAt)
variable [NeZero l] [NeZero n] {a : ℝ}

theorem Plan.Ready.witness {p : Plan} {D : Draw l n} {σ : Route (5*l) n} {y : Twists (5*l) n}
    (hc : Typical.Connected (wire D)) (x : Shorts (5*l) n) (u : Longs (5*l) n)
    (hl : ∀ i, low (x i)) (hp : pass (wire D) u) (hv : ∀ i, valid (decode σ x u i))
    (hb : (points (tags l n) σ (wire D) y x u:ℝ) < 1000*(mass (5*l) n:ℝ)*a)
    (h : p.Ready (Scalar.label ∘ kindOf x (emitted D y u))) :
    1 ≤ p.check a D σ y (kindOf x (emitted D y u)) := by
  let v := emitted D y u
  let z := kindOf x v
  rcases lt_or_ge (p.watch D σ y z) 1 with hw|hw
  · have ht := Plan.standard h hc hw
    refine le_add_of_nonneg_of_le (p.watch_nn _ _ _ _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.term_le D σ y x v hl) (p.scaleUp_pos a z).le)
    unfold v
    rw [Plan.score,Plan.shadow_emitted,Link.ratio_eq _ (p.field_abs _ _ _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (raw_lower D p.ask z σ y x u hp hv) (exp_pos _).le) (p.scaleUp_pos a z).le)
    rw [Plan.scaleUp,← exp_add,← exp_add]
    apply one_le_exp_iff.mpr
    unfold z v at *
    linarith only [ht,hb]
  exact le_add_of_le_of_nonneg hw (mul_nonneg (p.scaleUp_pos _ _).le (p.subcount_nn _ _ _ _))

structure Schedule (l n : ℕ) [NeZero n] where
  plan : Kinds l n → Plan
  ready : ∀ z, (plan z).Ready (Scalar.label ∘ z)

def familyCost (l n : ℕ) := (Fintype.card (Kind l):ℝ)^(3*n)*(Plan.riskBound l n + perKind l n)

namespace Schedule
variable (s : Schedule l n)

def detect (a : ℝ) (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) :=
  ∑ z, (s.plan z).check a D σ y z

omit [NeZero l] in
lemma detect_nn (a : ℝ) (D : Draw l n) (σ y) : 0 ≤ s.detect a D σ y :=
  sum_nonneg fun _ _ => Plan.check_nn _ _ _ _ _ _

lemma orient {D : Draw l n} {σ : Route (5*l) n} {y : Twists (5*l) n}
    (hc : Typical.Connected (wire D)) (h : ¬ HardAt a (tags l n) σ (wire D) y) :
    ∃ r : Cube (Name n), 1 ≤ s.detect a D (reroute r σ) (retwist r y) := by
  unfold HardAt at h
  push Not at h
  obtain ⟨x,u,hp,hv,hb⟩ := h
  let r := direction x
  have he (i) := pay_flip r (tags l n) σ (wire D) y x u i (hv i)
  have hh : points (tags l n) (reroute r σ) (wire D) (retwist r y) (turn r x) u =
      points (tags l n) σ (wire D) y x u := sum_congr rfl fun i _ => (he i).2
  let z := kindOf (turn r x) (emitted D (retwist r y) u)
  refine ⟨r,le_trans ?_ (single_le_sum
    (f := fun b => (s.plan b).check a D (reroute r σ) (retwist r y) b)
    (fun _ _ => Plan.check_nn _ _ _ _ _ _) (mem_univ z))⟩
  exact Plan.Ready.witness hc (turn r x) u (low_turn x) hp (fun i => (he i).1)
    (by rw [hh];exact hb) (s.ready z)

lemma detector (a : ℝ) (D : Draw l n) :
    (𝔼 σ, 𝔼 y, Gain.flag a D σ y) ≤ 2^(3*n)*(𝔼 σ, 𝔼 y, s.detect a D σ y) := by
  have hu (σ y) : Gain.flag a D σ y ≤
      ∑ r : Cube (Name n), s.detect a D (reroute r σ) (retwist r y) := by
    unfold Gain.flag
    split
    next H =>
      obtain ⟨r,hr⟩ := s.orient H.1 H.2
      exact hr.trans (single_le_sum (f := fun z => s.detect a D (reroute z σ) (retwist z y))
        (fun _ _ => s.detect_nn _ _ _ _) (mem_univ r))
    exact sum_nonneg fun _ _ => s.detect_nn _ _ _ _
  have he (r : Cube (Name n)) : (𝔼 σ, 𝔼 y, s.detect a D (reroute r σ) (retwist r y)) =
      𝔼 σ, 𝔼 y, s.detect a D σ y :=
    Fintype.expect_equiv (reroute r) _ _ fun _ =>
      Fintype.expect_equiv (retwist r) _ _ fun _ => rfl
  refine (expect_le_expect (fun σ _ => expect_le_expect (fun y _ => hu σ y))).trans_eq ?_
  simp only [expect_sum_comm,he,sum_const,card_univ,nsmul_eq_mul,Cube,Fintype.card_fun,
    name_card,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]

include s in
theorem first_moment (ha : AllowsMarked a) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, Gain.flag a D σ y) ≤ 2^(3*n)*familyCost l n := by
  refine (expect_le_expect (fun D _ => s.detector a D)).trans ?_
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [detect,expect_sum_comm]
  refine (sum_le_sum (s := univ) (fun z _ => (s.ready z).check_mean ha)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,name_card,Nat.cast_pow]
  rfl

end Schedule
end Prism.Strata
