module

public import Lemmata.TspBounds.TspKit.Fund

@[expose] public section

namespace Lemmata.TspBounds

/-! Local price certificates. Only five bits need to be tested at each
allowed twist. An extra pair of check traversals pays for the one mark
that can disappear when the check degree increases. -/
noncomputable section
namespace TspKit
open TspWeighted (Reading odd odd_false valid)
open Weave (odd_mod view)

structure Device where
  step : ℕ
  rail : ℕ
  shortV : Bool

def marks (u v r : ℕ) :=
  (if claim u v r false then 1 else 0) + (if claim u v r true then 1 else 0 : ℕ)

def fees (k half : ℕ) (D : Device) (a b r u v : ℕ) :=
  (armFloor k a + armFloor k b) * D.step + r * D.rail + (u+v+4*marks u v r)*half

def first (x : Reading) := x.1.toNat + x.2.1.toNat
def last (D : Device) (x : Reading) :=
  (if D.shortV then 1 else 2) * (x.2.2.1.toNat+x.2.2.2.toNat)

def mask (t a b f g : Bool) : Reading :=
  (a ^^ f,a ^^ g,b ^^ (if t then g else f),b ^^ (if t then f else g))

def Table (k half : ℕ) (D : Device) (t : Bool) (bound : Reading → ℕ) : Prop :=
  ∀ a b f g s : Bool, bound (mask t a b f g) ≤
    fees k half D a.toNat b.toNat (f.toNat+g.toNat+2*s.toNat)
      (first (mask t a b f g)) (last D (mask t a b f g))

instance (k half : ℕ) (D : Device) (t : Bool) (bound : Reading → ℕ) :
    Decidable (Table k half D t bound) := by unfold Table; infer_instance

lemma mask_valid (t a b f g : Bool) : valid (mask t a b f g) := by
  revert t a b f g
  decide +kernel

lemma floor_bit (k a : ℕ) : armFloor k (odd a).toNat = armFloor k a := by
  unfold armFloor
  cases odd a <;> rfl

lemma rail_min (r s : ℕ) : ∃ w : Bool,
    let R := (odd r).toNat+(odd s).toNat+2*w.toNat
    R ≤ r+s ∧ (R = 0 ↔ r+s = 0) := by
  by_cases h : 0 < r+s ∧ r%2 = 0 ∧ s%2 = 0
  · exact ⟨true,by simp only [odd_mod,Bool.toNat_true]; omega⟩
  exact ⟨false,by simp only [odd_mod,Bool.toNat_false]; omega⟩

lemma credit_mono {u v w r s : ℕ} (h : v = w ∨ v+4 ≤ w) (hz : r = 0 ↔ s = 0) :
    u+v+4*marks u v r ≤ u+w+4*marks u w s := by
  simp only [marks,claim,Bool.false_eq_true,ite_false,ite_true,hz]
  split_ifs <;> omega

lemma finite_price {k half : ℕ} {D : Device} {t : Bool} {bound : Reading → ℕ}
    (ht : Table k half D t bound) {a b r s u v : ℕ} {x : Reading}
    (hx : x = mask t (odd a) (odd b) (odd r) (odd s)) (hu : first x = u)
    (hv : last D x = v ∨ last D x+4 ≤ v) :
    valid x ∧ bound x ≤ fees k half D a b (r+s) u v := by
  subst x u
  obtain ⟨w,hr,hz⟩ := rail_min r s
  refine ⟨mask_valid _ _ _ _ _,(ht (odd a) (odd b) (odd r) (odd s) w).trans ?_⟩
  unfold fees
  rw [floor_bit,floor_bit]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hr))
    (Nat.mul_le_mul_right _ (credit_mono hv hz))

end TspKit
