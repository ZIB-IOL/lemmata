module

public import Lemmata.TspBounds.TspKit.PrismHandles

@[expose] public section

namespace Lemmata.TspBounds

/-! The weighted prism price inequality for every connected even walk,
on every wiring and every assignment of internal switch roles. The
record and its empty tests depend only on the parities of the walk. -/
noncomputable section
namespace Prism
open TspKit TspKit.Tariff Finset TspCount TspCount.Road
open Typical (Switch Node Route Wiring Slot Twists Link Contact Longs Shorts links checks
  Edge physical lift pass decode readLong readShort read_pass reads lists)
open Weave (counts)
open TspWeighted (Reading valid)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
variable {k n : ℕ}

def plan (v : Profile k n) := atFlag v (fun _ => false)
def rails (v : Profile k n) : Node k n → ℕ :=
  Sum.elim (fun i => size*(top v i false).rail) (fun _ => 1)
def cost (v : Profile k n) (σ : Route k n) (w : Wiring k n) : Edge k n → ℕ :=
  fee size 1233 (checks σ w) (plan v) (rails v)

def totalBase (v : Profile k n) := ∑ i, (plan v i).base size
def points (v : Profile k n) (σ : Route k n) (w : Wiring k n) (y : Twists k n)
    (x : Shorts k n) (p : Longs k n) :=
  ∑ i, toll (atFlag v (flagged w p) i) (lift y i) (decode σ x p i)

lemma table (v : Profile k n) (e : Switch k n → Bool) (y : Twists k n) (i : Node k n) :
    (atFlag v e i).Check (lift y i) (toll (atFlag v e i) (lift y i)) := by
  cases i with
  | inl i =>
    simp only [atFlag,Sum.elim_inl,top]
    split
    · exact inner_table _ _
    exact connector_table _
  | inr => exact joint_table

lemma price_data (v : Profile k n) (e : Switch k n → Bool) (i : Node k n) :
    (atFlag v e i).arm = (plan v i).arm ∧
    (atFlag v e i).secondHalf = (plan v i).secondHalf ∧
    (atFlag v e i).base size = (plan v i).base size ∧
    size*(atFlag v e i).rail ≤ rails v i := by
  cases i with
  | inl i =>
    simp only [plan,atFlag,rails,Sum.elim_inl,top]
    cases v i <;> simp [inner,connector,base]
  | inr j => exact ⟨rfl,rfl,rfl,Nat.zero_le _⟩

lemma same_price (v : Profile k n) (σ : Route k n) (w : Wiring k n)
    (e : Switch k n → Bool) :
    (fee size 1233 (checks σ w) (atFlag v e) (rails v) : Edge k n → ℕ) = cost v σ w := by
  have hr (x : Pin (Node k n)) : rate (atFlag v e) x = rate (plan v) x := by
    unfold rate
    split
    · exact (price_data _ _ _).2.1
    rw [initial,plan,initial]
  funext i
  rcases i with d|d|d|d
  · exact (price_data _ _ _).1
  · rfl
  · rfl
  simp only [cost,fee,Sum.elim_inr,edgePrice,hr]

theorem record (v : Profile k n) (σ : Route k n) (w : Wiring k n) (y : Twists k n)
    {f : Edge k n → ℕ} (h : (physical w σ y).Spanning f) :
    ∃ (x : Shorts k n) (p : Longs k n), pass w p ∧ (∀ i, valid (decode σ x p i)) ∧
      totalBase v + size*points v σ w y x p ≤ prices f (cost v σ w) + side := by
  let a := f ∘ Sum.inl
  let r := fun i => f (.inr (.inl i))
  let m := fun e => f (.inr (.inr (.inl e)))
  let p := fun e => f (.inr (.inr (.inr e)))
  have he : f = counts a r m p := by funext e; rcases e with _|_|_|_ <;> rfl
  rw [he] at h ⊢
  let e := flagged w (readLong w p)
  obtain ⟨hv,hu⟩ := Tariff.charge (S := size)
    (B := fun i => toll (atFlag v e i) (lift y i))
    (table v e y) (fun i => (price_data v e i).2.2.2) h (lists σ)
    (check_bound σ w p v e) (handles σ w m p v)
  rw [reads] at hv hu
  rw [same_price] at hu
  simp only [fun i => (price_data v e i).2.2.1,sum_add_distrib,← mul_sum] at hu
  refine ⟨readShort m,readLong w p,read_pass w p,hv,?_⟩
  rw [show side = size*(4*1233) by decide]
  exact hu

end Prism
