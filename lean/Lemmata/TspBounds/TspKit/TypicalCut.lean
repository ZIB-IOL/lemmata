module

public import Lemmata.TspBounds.TspKit.TypicalBoard
public import Lemmata.TspBounds.TspKit.CutMean
public import Lemmata.TspBounds.TspKit.PacketSupply

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The selected rows induce a two-ended mask on switches. The
boundary is read directly from the two transported marks. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color Name name_card)
variable {k n d t : ℕ}

def join (k n : ℕ) : Switch k n × Bool ≃ Contact k n := Equiv.prodAssoc _ _ _
def marks (S : Finset (Row k n)) : Cube (Slot k n) := fun j => decide (j.1 ∈ S)
def mask (w : Wiring k n) (S : Finset (Row k n)) := Cut.laid w (join k n) (marks S)
def border (w : Wiring k n) (S : Finset (Row k n)) := Cut.split (mask w S)
def support (w : Wiring k n) (S : Finset (Row k n)) := ones (border w S)

lemma marks_count (S : Finset (Row k n)) : ones (marks S) = 3*S.card := by
  have he : univ.filter (fun j => marks S j) = Packet.slots Color S := by
    ext z; simp [Packet.slots,marks]
  rw [ones,he,Packet.card_slots (by simp [Color] : Fintype.card Color = 3)]

lemma mask_at (w : Wiring k n) (S : Finset (Row k n)) (j : Switch k n × Bool) :
    mask w S j = decide ((w.symm (join k n j)).1 ∈ S) := rfl

lemma support_compl (w : Wiring k n) (S : Finset (Row k n)) :
    support w Sᶜ = support w S := by
  have he : border w Sᶜ = border w S := by
    funext j
    rw [border,border,Cut.split,Cut.split,mask_at,mask_at,mask_at,mask_at]
    simp
  rw [support,support,he]

def sizeRisk (w : Wiring k n) (d s : ℕ) :=
  ∑ S ∈ (univ : Finset (Row k n)).powersetCard s, Cut.rare d (mask w S)
def exposure (w : Wiring k n) (d t : ℕ) :=
  ∑ s ∈ range (4*k*n+1) with 2*t ≤ s ∧ 2*s ≤ 4*k*n, sizeRisk w d s

def Expands (w : Wiring k n) (d t : ℕ) : Prop :=
  ∀ S : Finset (Row k n), 2*t ≤ S.card → 2*S.card ≤ 4*k*n → d < support w S

lemma rare_nn (w : Wiring k n) (d : ℕ) (S : Finset (Row k n)) :
    0 ≤ Cut.rare d (mask w S) := by unfold Cut.rare; split <;> norm_num

lemma sizeRisk_nn (w : Wiring k n) (d s : ℕ) :
    0 ≤ sizeRisk w d s := sum_nonneg fun _ _ => rare_nn _ _ _

lemma exposure_nn (w : Wiring k n) (d t : ℕ) :
    0 ≤ exposure w d t := sum_nonneg fun _ _ => sizeRisk_nn _ _ _

lemma expands {w : Wiring k n} (h : exposure w d t < 1) : Expands w d t := by
  intro S hs hk
  by_contra! hh
  have he : Cut.rare d (mask w S) = 1 := ite_eq_left hh
  have h₁ := single_le_sum (f := fun S => Cut.rare d (mask w S)) (fun S _ => rare_nn w d S)
    (mem_powersetCard.mpr ⟨subset_univ S,rfl⟩)
  have h₂ : sizeRisk w d S.card ≤ exposure w d t := single_le_sum (f := sizeRisk w d) (fun s _ => sizeRisk_nn w d s)
    (mem_filter.mpr ⟨mem_range.mpr (by omega : S.card < 4*k*n+1),hs,hk⟩)
  exact h.not_ge (he.ge.trans (h₁.trans h₂))

lemma risk_at {s : ℕ} (ht : 2*t ≤ s) (hs : 2*s ≤ 4*k*n) (hd : d ≤ 6*k*n) :
    2^t * (𝔼 w : Wiring k n, sizeRisk w d s) ≤
      (3*(s:ℝ)+1)*(d+1)*(↑((12*k*n).choose d):ℝ) := by
  let R := 4*k*n
  let C := (3*(s:ℝ)+1)*(d+1)*(↑((12*k*n).choose d):ℝ)
  let A := (R.choose s:ℝ)
  have hA : 0 < A := by unfold A; exact_mod_cast Nat.choose_pos (by unfold R; omega : s ≤ R)
  have he (S : Finset (Row k n)) (hu : S ∈ univ.powersetCard s) :
      2^t * (𝔼 w, Cut.rare d (mask w S)) ≤ C/A := by
    have hc : 2*Fintype.card (Switch k n) = 3*R := by unfold R; rw [switch_card];ring
    have ho := Cut.small_prob (join k n) (marks S) ((marks_count S).trans
      (by rw [(mem_powersetCard.mp hu).2])) hc hs (by rwa [switch_card] : d ≤ Fintype.card (Switch k n)) ht
    rw [show 2*Fintype.card (Switch k n) = 12*k*n by rw [switch_card]; ring] at ho
    rw [le_div_iff₀ hA,mul_assoc,mul_comm _ A]
    exact ho
  simp only [sizeRisk,expect_sum_comm,mul_sum]
  refine le_trans (sum_le_sum he) ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  exact (mul_div_cancel₀ C hA.ne').le

end Typical
