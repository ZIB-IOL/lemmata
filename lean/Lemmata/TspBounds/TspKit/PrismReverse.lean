module

public import Lemmata.TspBounds.TspKit.PrismAverage

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Reversing short ends on a list exchanges and complements the
aligned readings. It preserves the toll of every valid record and
does not change its exterior coordinates or empty-row tests. -/
noncomputable section
namespace Prism
open TspKit TspKit.Shuffle Finset TspCount
open scoped BigOperators Classical
open FixedHost.Rank (Cube)
open Typical (Row Slot Switch Contact Wiring Twists Route Short Shorts Longs pass decode
  Bits Node panel align index lift)
open TspWeighted (Reading valid)
open Weave (Color Name name_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable {k l n : ℕ}

def hits (x : Short k) (b : Bool) := #(univ.filter fun j => x b j)
def low (x : Short k) := hits x false + hits x true ≤ 2*k
def reflect (x : Short k) : Short k := fun b j => !x (!b) j
def direction (x : Shorts k n) : Cube (Name n) := fun v => decide (¬ low (x v))
def turn (r : Cube (Name n)) (x : Shorts k n) : Shorts k n :=
  fun i => if r i then reflect (x i) else x i

lemma hits_rev (x : Short k) (b : Bool) : hits (reflect x) b = 2*k-hits x (!b) := by
  rw [hits,show (univ.filter fun j => reflect x b j) =
    (univ.filter fun j => x (!b) j)ᶜ by ext; simp [reflect],card_compl,Fintype.card_fin]
  rfl

lemma low_turn (x : Shorts k n) (i : Name n) : low (turn (direction x) x i) := by
  by_cases h : low (x i)
  · simp [turn,direction,h]
  have he (b) : hits (x i) b ≤ 2*k :=
    (card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_fin])
  simp only [turn,direction,h,not_false_eq_true,decide_true,ite_true]
  rw [low,hits_rev,hits_rev]
  unfold low at h
  have := he false
  have := he true
  simp only [Bool.not_false,Bool.not_true]
  omega

def reroute (r : Cube (Name n)) : Equiv.Perm (Route k n) where
  toFun σ i b := σ i (b ^^ r i)
  invFun σ i b := σ i (b ^^ r i)
  left_inv σ := by funext i b; simp
  right_inv σ := by funext i b; simp

def retwist (r : Cube (Name n)) : Equiv.Perm (Twists k n) :=
  TspWeighted.shiftBy fun j => r j.1

lemma ordinary_flip : ∀ a b t : Bool, ∀ p : Bits, ∀ u v : Bool,
    (valid (Typical.record a b p) ↔ valid (Typical.record (!b) (!a) p)) ∧
    toll (if u then inner v else connector) (t ^^ true) (Typical.record (!b) (!a) p) =
      toll (if u then inner v else connector) t (Typical.record a b p) := by
  decide +kernel

lemma joint_flip : ∀ a b c d : Bool, valid (align a b c d) →
    valid (align (!b) (!a) (!d) (!c)) ∧
    toll joint false (align (!b) (!a) (!d) (!c)) = toll joint false (align a b c d) := by
  decide +kernel

lemma pay_flip (r : Cube (Name n)) (v : Profile k n) (σ : Route k n) (w : Wiring k n)
    (y : Twists k n) (x : Shorts k n) (p : Longs k n) (i : Node k n)
    (h : valid (decode σ x p i)) :
    valid (decode (reroute r σ) (turn r x) p i) ∧
      toll (atFlag v (flagged w p) i) (lift (retwist r y) i)
        (decode (reroute r σ) (turn r x) p i) =
      toll (atFlag v (flagged w p) i) (lift y i) (decode σ x p i) := by
  rcases i with ⟨u,j⟩|⟨u,j⟩
  · change valid (Typical.record (turn r x u false j) (turn r x u true j) (p u j)) ∧
      toll (top v (u,j) (flagged w p (u,j))) (y (u,j) ^^ r u)
        (Typical.record (turn r x u false j) (turn r x u true j) (p u j)) =
      toll (top v (u,j) (flagged w p (u,j))) (y (u,j))
        (Typical.record (x u false j) (x u true j) (p u j))
    cases hr : r u
    · simp [turn,hr]; exact h
    have H := ordinary_flip (x u false j) (x u true j) (y (u,j)) (p u j) (v (u,j))
      (flagged w p (u,j))
    simp only [turn,hr,ite_true,reflect,Bool.not_false,Bool.not_true]
    exact ⟨H.1.mp h,H.2⟩
  change valid (panel (Shuffle.move (reroute r σ u) (turn r x u)) j) ∧
    toll joint false (panel (Shuffle.move (reroute r σ u) (turn r x u)) j) =
    toll joint false (panel (Shuffle.move (σ u) (x u)) j)
  cases hr : r u
  · simp [panel,turn,Shuffle.move,reroute,hr]; exact h
  simp only [panel,turn,Shuffle.move,reroute,hr,ite_true,Equiv.coe_fn_mk,reflect,
    Bool.not_false,Bool.not_true,Bool.false_xor,Bool.xor_self,Function.comp_apply]
  exact joint_flip _ _ _ _ h



def Cheap (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) : Prop :=
  ∃ (x : Shorts (5*l) n) (p : Longs (5*l) n), (∀ i, low (x i)) ∧ pass (wire D) p ∧
    (∀ i, valid (decode σ x p i)) ∧
    (points (tags l n) σ (wire D) y x p:ℝ) < 1000*(mass (5*l) n:ℝ)*τ

lemma orient {D : Draw l n} {σ : Route (5*l) n} {y : Twists (5*l) n}
    (h : ¬ Hard (tags l n) σ (wire D) y) :
    ∃ r : Cube (Name n), Cheap D (reroute r σ) (retwist r y) := by
  unfold Hard at h
  push Not at h
  obtain ⟨x,p,hp,hv,hc⟩ := h
  let r := direction x
  have he (i) := pay_flip r (tags l n) σ (wire D) y x p i (hv i)
  refine ⟨r,turn r x,p,low_turn x,hp,fun i => (he i).1,?_⟩
  have hh : points (tags l n) (reroute r σ) (wire D) (retwist r y) (turn r x) p =
      points (tags l n) σ (wire D) y x p := sum_congr rfl fun i _ => (he i).2
  rw [hh]
  exact hc

theorem bad_up (D : Draw l n) (B : Route (5*l) n → Twists (5*l) n → ℝ)
    (hb : ∀ σ y, 0 ≤ B σ y)
    (h : ∀ σ y, Typical.Connected (wire D) → Cheap D σ y → 1 ≤ B σ y) :
    (𝔼 σ, 𝔼 y, bad D σ y) ≤ 2^(3*n)*(𝔼 σ, 𝔼 y, B σ y) := by
  have hu (σ y) : bad D σ y ≤
      ∑ r : Cube (Name n), B (reroute r σ) (retwist r y) := by
    unfold bad
    split
    next H =>
      obtain ⟨r,hr⟩ := orient H.2
      exact (h _ _ H.1 hr).trans (single_le_sum (f := fun z => B (reroute z σ) (retwist z y))
        (fun _ _ => hb _ _) (mem_univ r))
    exact sum_nonneg fun _ _ => hb _ _
  have he (r : Cube (Name n)) : (𝔼 σ, 𝔼 y, B (reroute r σ) (retwist r y)) = 𝔼 σ, 𝔼 y, B σ y :=
    Fintype.expect_equiv (reroute r) _ _ fun _ =>
      Fintype.expect_equiv (retwist r) _ _ fun _ => rfl
  refine (expect_le_expect (fun σ _ => expect_le_expect (fun y _ => hu σ y))).trans_eq ?_
  simp only [expect_sum_comm,he,sum_const,card_univ,nsmul_eq_mul,Cube,Fintype.card_fun,
    name_card,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]

end Prism
