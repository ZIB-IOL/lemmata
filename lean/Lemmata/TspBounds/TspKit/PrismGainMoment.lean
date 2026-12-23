module

public import Lemmata.TspBounds.TspKit.PrismGainCount
public import Lemmata.TspBounds.TspKit.PrismGainSelection

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The two competing certificates for a cheap record are the boosted
deviation alarm and the weighted count at the requested saving. -/
noncomputable section
namespace Prism.Gain
open TspKit Finset TspCount LocalTest Real Filter
open scoped BigOperators Classical
open Typical (Route Twists Connected)
open Weave (Name name_card)
open FixedHost.Rank (Cube)
open Tensor.Pack.Quad (ListBound)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ} {a price g : ℝ}

def detect (a : ℝ) (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) :=
  Test.alarm (boosted (l := l)) D y + boost a l n * count D probe σ y

lemma detect_nn (a : ℝ) (D : Draw l n) (σ y) : 0 ≤ detect a D σ y :=
  add_nonneg (Test.alarm_nn (boosted (l := l)) _ _) (mul_nonneg (boost_pos _ _ _).le (count_nn _ _ _ _))

lemma orient {D : Draw l n} {σ : Route (5*l) n} {y : Twists (5*l) n}
    (hc : Connected (wire D)) (h : ¬ HardAt a (tags l n) σ (wire D) y) :
    ∃ r : Cube (Name n), 1 ≤ detect a D (reroute r σ) (retwist r y) := by
  unfold HardAt at h
  push Not at h
  obtain ⟨x,p,hp,hv,hb⟩ := h
  let r := direction x
  have he (i) := pay_flip r (tags l n) σ (wire D) y x p i (hv i)
  refine ⟨r,?_⟩
  rcases lt_or_ge (Test.alarm (boosted (l := l)) D (retwist r y)) 1 with ha|ha
  · have hh : points (tags l n) (reroute r σ) (wire D) (retwist r y) (turn r x) p =
        points (tags l n) σ (wire D) y x p := sum_congr rfl fun i _ => (he i).2
    exact le_add_of_nonneg_of_le (Test.alarm_nn (boosted (l := l)) _ _) (witness (Test.below (boosted (l := l)) hc ha)
      (turn r x) p (low_turn x) hp (fun i => (he i).1) (by rw [hh];exact hb))
  exact le_add_of_le_of_nonneg ha (mul_nonneg (boost_pos _ _ _).le (count_nn _ _ _ _))

lemma detector (a : ℝ) (D : Draw l n) :
    (𝔼 σ, 𝔼 y, flag a D σ y) ≤ 2^(3*n)*(𝔼 σ, 𝔼 y, detect a D σ y) := by
  have hu (σ y) : flag a D σ y ≤
      ∑ r : Cube (Name n), detect a D (reroute r σ) (retwist r y) := by
    unfold flag
    split
    next H =>
      obtain ⟨r,hr⟩ := orient H.1 H.2
      exact hr.trans (single_le_sum (f := fun z => detect a D (reroute z σ) (retwist z y))
        (fun _ _ => detect_nn _ _ _ _) (mem_univ r))
    exact sum_nonneg fun _ _ => detect_nn _ _ _ _
  have he (r : Cube (Name n)) : (𝔼 σ, 𝔼 y, detect a D (reroute r σ) (retwist r y)) =
      𝔼 σ, 𝔼 y, detect a D σ y :=
    Fintype.expect_equiv (reroute r) _ _ fun _ =>
      Fintype.expect_equiv (retwist r) _ _ fun _ => rfl
  refine (expect_le_expect (fun σ _ => expect_le_expect (fun y _ => hu σ y))).trans_eq ?_
  simp only [expect_sum_comm,he,sum_const,card_univ,nsmul_eq_mul,Cube,Fintype.card_fun,
    name_card,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]

theorem first_moment [NeZero l] [NeZero n] (h : ListBound price) (ha : Allows price a) :
    (𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, flag a D σ y) ≤
    2^(3*n)*(Test.budget (Kind l) l n + totalBudget l n) := by
  refine (expect_le_expect (fun D _ => detector a D)).trans ?_
  rw [← mul_expect]
  simp only [detect,expect_add_distrib,Fintype.expect_const]
  exact mul_le_mul_of_nonneg_left (add_le_add (Test.estimate (l := l) (n := n) (boosted (l := l)) boosted_bounded)
    (count_le (l := l) (n := n) h ha)) (by positivity)

theorem of_list (h : ListBound price) (ha : Allows price a) (hg : Budget a g) : Both g := by
  obtain ⟨l,hl,hr⟩ := large.exists
  have : NeZero l := ⟨hl.ne'⟩
  apply of_rare hg hl
  filter_upwards [fast hr,eventually_gt_atTop (0:ℕ)] with n he hn
  have : NeZero n := ⟨hn.ne'⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (first_moment h ha) (by positivity)) he

end Prism.Gain
