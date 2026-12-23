module

public import Lemmata.TspBounds.TspKit.TypicalDegree

@[expose] public section

namespace Lemmata.TspBounds

/-! Read any connected even spanning walk as a record. In particular
the lower bound concerns true tours and allows all adverse repairs. -/
noncomputable section
set_option synthInstance.maxSize 1024
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card counts)
open TspWeighted (Reading odd odd_add)
variable {k n : ℕ}

def readShort (m : Link k n → ℕ) : Shorts k n :=
  fun v e j => odd (m ((v,j),e)) ^^ e
def readLong (w : Wiring k n) (p : Slot k n → ℕ) : Longs k n :=
  fun v j => (odd ((triangle w).deg p (v,j,false)),odd ((triangle w).deg p (v,j,true)))

lemma read_pass (w : Wiring k n) (p : Slot k n → ℕ) : pass w (readLong w p) := by
  intro i
  have he (z : Contact k n) : word (readLong w p z.1) z.2 = odd ((triangle w).deg p z) := by
    rcases z with ⟨v,j,b⟩; cases b <;> rfl
  change parity (fun c => word (readLong w p (w (i,c)).1) (w (i,c)).2) = false
  simp only [parity,he,triangle_deg,odd_add]
  let a (c : Color) := odd (p (i,c))
  change (a 0 ^^ a 2 ^^ (a 1 ^^ a 0) ^^ (a 2 ^^ a 1)) = false
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

lemma reads (σ : Route k n) (w : Wiring k n) (m : Link k n → ℕ) (p : Slot k n → ℕ) :
    reading (links σ) (checks σ w) m p = decode σ (readShort m) (readLong w p) := by
  let z (x : Pin (Node k n)) := (links σ).deg m x + (checks σ w).deg p x
  funext x
  rcases x with ⟨v,j⟩ | ⟨v,i⟩
  · change Weave.view (z (upPin (v,j) false)) (z (upPin (v,j) true))
      (z (downPin (v,j,false))) (z (downPin (v,j,true))) = _
    simp [z,up_link,up_check,down_link,down_check,Weave.view,decode,readShort,readLong,record]
  change Weave.view (z (jointPin (v,i) false false)) (z (jointPin (v,i) false true))
    (z (jointPin (v,i) true false)) (z (jointPin (v,i) true true)) = _
  simp [z,joint_link,joint_check,Weave.view,decode,panel,align,Shuffle.move,readShort,outgoing]

def baseline (j : Node k n) := j.elim (fun _ => base) (fun _ => fixedBase)
def bill (y : Twists k n) (i : Node k n) (x : Reading) := baseline i + unit * payment y i x
def floorCost (k n : ℕ) := base * (6*k*n) + fixedBase * (3*k*n)
def minimum (k n : ℕ) : ℝ := floorCost k n + unit * (6000*(k:ℝ)*n*tau)

lemma joint_card (k n : ℕ) : Fintype.card (Joint k n) = 3*k*n := by
  rw [Fintype.card_prod,name_card,Fintype.card_fin]; ring

lemma table (y : Twists k n) (i : Node k n) :
    Table inner half (device i) (lift y i) (bill y i) := by
  cases i with
  | inl j => exact ordinary_table (y j)
  | inr => exact junction_table

lemma baseline_sum (k n : ℕ) :
    ∑ i : Node k n, baseline i = floorCost k n := by
  rw [Fintype.sum_sum_type]
  simp only [baseline,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,joint_card,
    smul_eq_mul,floorCost]
  ring

theorem walk_cost {σ : Route k n} {w : Wiring k n} {y : Twists k n}
    (ht : standard w y) (hz : threshold k n * Z w σ y < 1)
    {q : Edge k n → ℕ} (h : (physical w σ y).Spanning q) :
    minimum k n ≤ prices q (fare half device) := by
  let a := q ∘ Sum.inl
  let r := fun e => q (.inr (.inl e))
  let m := fun e => q (.inr (.inr (.inl e)))
  let p := fun e => q (.inr (.inr (.inr e)))
  have he : q = counts a r m p := by funext e; rcases e with _|_|_|_ <;> rfl
  rw [he] at h ⊢
  obtain ⟨hv,hu⟩ := spanning_charge (typed σ w) (lists σ) (table y) h
  rw [reads] at hv hu
  have hh := included ht hz (read_pass w p) hv
  simp only [bill,sum_add_distrib,baseline_sum,← mul_sum] at hu
  refine le_trans ?_ (Nat.cast_le.mpr hu)
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg _)) _

end Typical
