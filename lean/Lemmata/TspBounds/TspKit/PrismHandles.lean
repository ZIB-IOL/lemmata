module

public import Lemmata.TspBounds.TspKit.PrismExterior

@[expose] public section

namespace Lemmata.TspBounds

/-! Each positive even incidence on a live row removes the need
for a full repeated link at its switch. -/
noncomputable section
namespace Prism
open TspKit TspKit.Tariff Finset
open Typical (Switch Node Route Wiring Slot Twists Link Contact Longs links checks
  triangle upPin downPin jointPin up_link up_check down_link down_check
  joint_link joint_check triangle_deg readLong word whereAt)
open Weave (Color total odd_mod view)
set_option synthInstance.maxSize 4096
variable {k n : ℕ}

lemma initial (v : Profile k n) (e : Switch k n → Bool) (i : Node k n) :
    (atFlag v e i).firstHalf = 1233 := by
  cases i with
  | inl i => simp only [atFlag,Sum.elim_inl,top]; split <;> rfl
  | inr => rfl

lemma capped (v : Profile k n) (e : Switch k n → Bool) (i : Node k n) :
    (atFlag v e i).repeatFee ≤ 4*1233 := by
  cases i with
  | inl i => simp only [atFlag,Sum.elim_inl,top]; cases v i <;> cases e i <;> decide
  | inr => exact Nat.le_refl _

lemma rate_links (σ : Route k n) (v : Profile k n) (e : Switch k n → Bool)
    (a : Link k n) :
    rate (atFlag v e) ((links σ).src a) + rate (atFlag v e) ((links σ).dst a) = 2*1233 := by
  rcases a with ⟨⟨b,j⟩,d⟩
  let z := whereAt σ b j d
  change (atFlag v e (.inl (b,j))).firstHalf +
    (if z.2 then joint.secondHalf else joint.firstHalf) = _
  rw [initial]
  cases z.2 <;> rfl

lemma front_eq (σ : Route k n) (w : Wiring k n) (m : Link k n → ℕ)
    (p : Slot k n → ℕ) (i : Node k n) :
    front (reading (links σ) (checks σ w) m p i) =
      total (supply (links σ) m (paid w p)) (i,false) := by
  have he (b) : (checks σ w).deg p ((i,false),b) = 0 := (Typical.typed σ w).left p i b
  have hz (b) : paid w p ((i,false),b) = 0 := by cases i <;> rfl
  simp only [front,reading,view,total,supply,he,hz,add_zero,odd_mod]

lemma back_room (σ : Route k n) (w : Wiring k n) (m : Link k n → ℕ)
    (p : Slot k n → ℕ) (v : Profile k n) (i : Node k n) :
    Room (atFlag v (flagged w (readLong w p)) i)
      (reading (links σ) (checks σ w) m p i)
      (total (supply (links σ) m (paid w p)) (i,true)) := by
  rcases i with ⟨b,j⟩|⟨b,j⟩
  · have hm (d) : (links σ).deg m ((.inl (b,j),true),d) = 0 := down_link σ m (b,j,d)
    have hc (d) : (checks σ w).deg p ((.inl (b,j),true),d) =
        (triangle w).deg p (socket (b,j) d) := down_check σ w p (b,j,d)
    have hz (d) : paid w p ((.inl (b,j),true),d) =
        allocationAt w p (socket (b,j) d) := rfl
    have hr (h : flagged w (readLong w p) (b,j) ≠ true) :
        (top v (b,j) (flagged w (readLong w p) (b,j))).repeatFee ≤
        2*(top v (b,j) (flagged w (readLong w p) (b,j))).secondHalf := by
      rw [Bool.eq_false_iff.mpr h]
      unfold top
      split <;> decide
    simp only [Room,atFlag,Sum.elim_inl,back,reading,view,total,supply,hc,hm,hz,odd_mod,
      zero_add,Nat.zero_mod]
    have h₀ := allocation_cases w p (socket (b,j) false)
    have h₁ := allocation_cases w p (socket (b,j) true)
    by_cases h : flagged w (readLong w p) (b,j) = true
    · simp only [flagged,Bool.and_eq_true] at h
      rw [h₀.resolve_right (fun k => k.2 h.1),h₁.resolve_right (fun k => k.2 h.2)]
      exact Or.inl rfl
    have ha := hr h
    omega
  · have hc (d) : (checks σ w).deg p ((.inr (b,j),true),d) = 0 :=
      joint_check σ w p b j true d
    have hz (d) : paid w p ((.inr (b,j),true),d) = 0 := rfl
    left
    simp only [back,reading,view,total,supply,hc,hz,add_zero,odd_mod]

theorem handles (σ : Route k n) (w : Wiring k n) (m : Link k n → ℕ)
    (p : Slot k n → ℕ) (v : Profile k n) :
    Handles 1233 (links σ) (checks σ w) (atFlag v (flagged w (readLong w p))) m p (paid w p) :=
  ⟨initial _ _,capped _ _,rate_links _ _ _,front_eq _ _ _ _,back_room _ _ _ _ v⟩

end Prism
