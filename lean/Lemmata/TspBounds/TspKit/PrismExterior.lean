module

public import Lemmata.TspBounds.TspKit.VariableChecks
public import Lemmata.TspBounds.TspKit.PrismBudget
public import Lemmata.TspBounds.TspKit.TypicalWalk

@[expose] public section

namespace Lemmata.TspBounds

/-! The two empty-row flags are computed directly from a record.
Check support and incidence payments for the alternating lists. -/
noncomputable section
namespace Prism
open TspKit TspKit.Tariff Finset TspCount TspCount.Road
open Typical (Switch Node Route Wiring Slot Twists Link Contact Longs links checks
  triangle upPin downPin jointPin up_link up_check down_link down_check
  joint_link joint_check triangle_deg readLong word)
open Weave (Color)
open TspWeighted (odd odd_false)
set_option synthInstance.maxSize 4096
variable {k n : ℕ}

abbrev Profile (k n : ℕ) := Switch k n → Bool

def top (v : Profile k n) (j : Switch k n) (b : Bool) :=
  if v j then inner b else connector

def atFlag (v : Profile k n) (e : Switch k n → Bool) : Node k n → Tariff :=
  Sum.elim (fun i => top v i (e i)) (fun _ => joint)

def test (w : Wiring k n) (p : Longs k n) (i : Typical.Row k n) :=
  decide (∀ c : Color, word (p (w (i,c)).1) (w (i,c)).2 = false)

def socket (i : Switch k n) (b : Bool) : Contact k n := (i.1,i.2,b)
def flagged (w : Wiring k n) (p : Longs k n) (i : Switch k n) :=
  test w p (w.symm (socket i false)).1 && test w p (w.symm (socket i true)).1

def allocationAt (w : Wiring k n) (p : Slot k n → ℕ) (x : Contact k n) :=
  let z := w.symm x
  Row.assigned (fun c => p (z.1,c)) z.2
def paid (w : Wiring k n) (p : Slot k n → ℕ) : Pin (Node k n) → ℕ
  | ((.inl j,true),b) => allocationAt w p (socket j b)
  | _ => 0

lemma empty_flag (w : Wiring k n) (p : Slot k n → ℕ) (i : Typical.Row k n) :
    test w (readLong w p) i = true ↔ Row.Empty (fun c => p (i,c)) := by
  have he (z : Contact k n) : word (readLong w p z.1) z.2 = odd ((triangle w).deg p z) := by
    rcases z with ⟨v,j,b⟩; cases b <;> rfl
  simp only [test,decide_eq_true_eq,he,triangle_deg,odd_false,Nat.even_iff,
    Row.empty_degree,Row.degree]

lemma row_payment (σ : Route k n) (w : Wiring k n) (p : Slot k n → ℕ) :
    Rows (checks σ w) p (paid w p) := by
  have hs (z) : (checks σ w).src z = downPin (w z) := rfl
  have hd (x) : paid w p (downPin x) = allocationAt w p x := by
    rcases x with ⟨v,j,b⟩; rfl
  constructor
  · intro i c; rfl
  · intro a b he
    rw [hs,hs] at he
    apply w.injective
    have ht : Function.Injective (downPin (k := k) (n := n)) := by
      rintro ⟨v,j,d⟩ ⟨u,i,e⟩
      simp [downPin]
      tauto
    exact ht he
  · intro i c; rw [hs,down_check,triangle_deg]; rfl
  · intro i c
    rw [hs,hd,allocationAt]
    simp
  · rintro ⟨⟨j|j,a⟩,b⟩ hx
    · cases a
      · rfl
      exfalso
      apply hx (w.symm (socket j b))
      rw [hs,w.apply_symm_apply]
      rfl
    cases a <;> rfl

lemma check_bound (σ : Route k n) (w : Wiring k n) (p : Slot k n → ℕ)
    (v : Profile k n) (e : Switch k n → Bool) :
    Budget 1233 (checks σ w) (atFlag v e) p (support p) (paid w p) := by
  apply (row_payment σ w p).budget (v := 2231) (by decide)
  intro x
  change 2231 ≤ (top v ((w x).1,(w x).2.1) _).secondHalf
  unfold top
  split <;> norm_num [inner,connector]

lemma allocation_cases (w : Wiring k n) (p : Slot k n → ℕ) (x : Contact k n) :
    (triangle w).deg p x % 2 = allocationAt w p x ∨
    (triangle w).deg p x % 2 + 2 ≤ allocationAt w p x ∧
        test w (readLong w p) (w.symm x).1 ≠ true := by
  obtain ⟨⟨i,c⟩,rfl⟩ := w.surjective x
  rw [triangle_deg]
  simp only [allocationAt,w.symm_apply_apply,Ne,empty_flag]
  exact Row.extend (fun d => p (i,d)) c

end Prism
