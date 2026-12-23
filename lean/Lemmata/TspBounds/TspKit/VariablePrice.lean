module

public import Lemmata.TspBounds.TspKit.Table

@[expose] public section

namespace Lemmata.TspBounds

/-! Local part of a packet price certificate. A marked second arm can
attach at a live check for two half-prices. When both its checks are
empty, or when it is on a junction, charge a full repeated short link.
The graph-wide allocation of these charges is separate. -/
noncomputable section
namespace TspKit
open TspWeighted (Reading odd valid)

structure Tariff where
  arm : ℕ
  rail : ℕ
  firstHalf : ℕ
  secondHalf : ℕ
  repeatFee : ℕ

namespace Tariff

def front (x : Reading) := x.1.toNat + x.2.1.toNat
def back (x : Reading) := x.2.2.1.toNat + x.2.2.2.toNat

def credit (P : Tariff) (n : ℕ) (x : Reading) :=
  front x * P.firstHalf + back x * P.secondHalf +
  (if front x = 0 ∧ n = 0 then 4*P.firstHalf else 0) +
  (if back x = 0 ∧ (front x = 0 ∨ n = 0) then P.repeatFee else 0)

def cost (P : Tariff) (S a b n : ℕ) (x : Reading) :=
  (armFloor (S+1) a + armFloor (S+1) b)*P.arm +
  S*(n*P.rail + P.credit n x)

def base (P : Tariff) (S : ℕ) :=
  (2*S+4)*P.arm + S*(P.rail+P.firstHalf+P.secondHalf)

def Check (P : Tariff) (t : Bool) (bound : Reading → ℕ) :=
  ∀ a b f g s : Bool,
    let x := mask t a b f g
    let n := f.toNat + g.toNat + 2*s.toNat
    P.base 1 + bound x ≤ P.cost 1 a.toNat b.toNat n x

instance (P : Tariff) (t : Bool) (bound : Reading → ℕ) :
    Decidable (P.Check t bound) := by unfold Check; infer_instance

lemma linear (P : Tariff) (S a b n : ℕ) (x : Reading) :
    P.cost S a b n x + S*(4*P.arm) = S*P.cost 1 a b n x + 4*P.arm := by
  unfold cost armFloor
  split_ifs <;> ring

lemma lift (P : Tariff) {t : Bool} {bound : Reading → ℕ} (ht : P.Check t bound)
    (S a b r s : ℕ) {x : Reading}
    (hx : x = mask t (odd a) (odd b) (odd r) (odd s)) :
    valid x ∧ P.base S + S*bound x ≤ P.cost S a b (r+s) x := by
  obtain ⟨w,hn,hz⟩ := rail_min r s
  let n := (odd r).toNat+(odd s).toNat+2*w.toNat
  have he : n ≤ r+s := hn
  have hzero : n = 0 ↔ r+s = 0 := hz
  have hc : P.credit n x = P.credit (r+s) x := by simp only [credit,hzero]
  have hi : P.base 1 + bound x ≤ P.cost 1 (odd a).toNat (odd b).toNat n x := by
    rw [hx]
    exact ht (odd a) (odd b) (odd r) (odd s) w
  have hs : P.base S + S*bound x ≤ P.cost S (odd a).toNat (odd b).toNat n x := by
    have hh := P.linear S (odd a).toNat (odd b).toNat n x
    have hb : P.base S + S*(4*P.arm) = S*P.base 1 + 4*P.arm := by unfold base; ring
    have h := Nat.mul_le_mul_left S hi
    rw [Nat.mul_add] at h
    omega
  refine ⟨hx.symm ▸ mask_valid _ _ _ _ _,hs.trans ?_⟩
  unfold cost
  rw [floor_bit,floor_bit,hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)) _

end Tariff
end TspKit
