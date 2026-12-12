module

public import Lemmata.PerfectComm.Multi.Last

/-! A block of 8J fixed-scale calls supplies the initial multiplicity.
Both width and precision at the bottom are linear in J. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {b e J A : ℕ}

def Seed (G : SimpleGraph α) (b J A : ℕ) :=
  CanDiscount G b 4 (24*J) (256*b) (A*b^2)

theorem initial : ∃ h A : ℕ, 8 ≤ h ∧
    ∀ J : ℕ, 0 < J → ∀ {α : Type} [Fintype α] {G : SimpleGraph α},
      Perfect G → Seed G (h*J) J A := by
  obtain ⟨b,fb⟩ := family_one
  obtain ⟨C,go⟩ := fb (5+4*width b) (by positivity)
  let h := 2*width b
  have hp := width_pos b
  have hp' : 1 ≤ h := by unfold h; omega
  refine ⟨8*h,C+260,by omega,?_⟩
  intro J pj α _ G pg
  let m := 8*h*J
  have hm : h ≤ m := by
    unfold m
    exact le_trans (by omega : h ≤ 8*h) (Nat.le_mul_of_pos_right _ pj)
  have pm : 1 ≤ m := hp'.trans hm
  have clean := clean_of_perfect pg
  have st : Stages G 1 h (260*m) (C + 260*m*h) := by
    intro w V P nn legal inside
    have size : (5+4*width b)*1 ≤ 260*m := by unfold h at hm; omega
    have red := go 1 (by decide) clean nn legal inside
    simp only [one_pow,mul_one] at red
    apply (stage clean nn legal inside (by decide : 0 < 1) size
      (by simpa only [mul_one] using red)).pad
    unfold h
    exact le_of_eq (by ring)
  have cost : 8*J*(C+260*m*h) ≤ (C+260)*m^2 := by
    have small : 8*J ≤ m := by unfold m; nlinarith
    have less := Nat.mul_le_mul_right C (small.trans (by nlinarith : m ≤ m^2))
    have val : 8*J*(260*m*h) = 260*m^2 := by unfold m; ring
    rw [mul_add,val,add_mul]
    exact Nat.add_le_add (by linarith only [less]) le_rfl
  intro w V P nn legal inside
  have budget : 256*m + 4*1*(h*(8*J)) ≤ 260*m := by unfold m; exact le_of_eq (by ring)
  apply (many st (by decide) nn legal inside budget).mono cost
  intro Q _ tr
  obtain ⟨U,uv,l,logs,len,live,low⟩ := tr.result
  refine ⟨U,uv,l,logs,fun f => (slot_len l f).trans (len.trans_eq (by ring)),live,?_⟩
  simpa only [show 3*1*(8*J)=24*J by ring] using low

end Lemmata.PerfectComm.Multi
