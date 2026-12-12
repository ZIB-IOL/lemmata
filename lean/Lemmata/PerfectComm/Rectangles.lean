module

public import Lemmata.PerfectComm.Protocol
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A protocol partitions the positive entries into rectangles. The result
works on an arbitrary promise, without a rectangle assumption on the promise. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type}

structure Partition (P : Promise α) (b : ℕ) where
  I : Type
  [finite : Fintype I]
  bound : Fintype.card I ≤ 2^b
  left : I → Finset α → Prop
  right : I → Finset α → Prop
  exact_sum : ∀ K S, P K S →
    (∑ i : I, (bit (left i K ∧ right i S) : ℝ)) = if Disjoint K S then 1 else 0

attribute [instance] Partition.finite

private theorem combine {P : Promise α} {a b : ℕ} (who : Bool)
    (msg : Finset α → Fin (2^a))
    (p : ∀ i, Partition (fun K S => P K S ∧ msg (side who K S) = i) b) :
    Nonempty (Partition P (a+b)) := by
  let I := (i : Fin (2^a)) × (p i).I
  have cap : Fintype.card I ≤ 2^(a+b) := by
    unfold I
    rw [Fintype.card_sigma,pow_add]
    calc
      _ ≤ ∑ _i : Fin (2^a), 2^b := sum_le_sum fun i _ => (p i).bound
      _ = _ := by simp
  let f (z : I) (K : Finset α) := (who = true → msg K = z.1) ∧ (p z.1).left z.2 K
  let g (z : I) (S : Finset α) := (who = false → msg S = z.1) ∧ (p z.1).right z.2 S
  refine ⟨{ I := I, bound := cap, left := f, right := g, exact_sum := ?_ }⟩
  intro K S hp
  let t := msg (side who K S)
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · have eq := (p t).exact_sum K S ⟨hp,rfl⟩
    refine Eq.trans ?_ eq
    apply sum_congr rfl
    intro j _

    cases who <;> simp [f,g,t,side]
  · intro i _ ne
    apply sum_eq_zero
    intro j _
    have hh : msg (side who K S) ≠ i := Ne.symm ne
    cases who <;> simp [side] at hh <;> simp [f,g,hh,bit]
  · simp

theorem Can.rectangles {P : Promise α} {b : ℕ} (h : Can P b) :
    Nonempty (Partition P b) := by
  induction h with
  | @leaf P z valid =>
    refine ⟨{ I := Unit, bound := by simp, left := fun _ _ => z, right := fun _ _ => True,
              exact_sum := ?_ }⟩
    intro K S hp
    simp [valid K S hp,bit]
  | ask who msg _ ih => exact combine who msg fun i => Classical.choice (ih i)
  | weaken _ sub cost ih =>
    obtain ⟨p⟩ := ih
    exact ⟨{ I := p.I, bound := p.bound.trans (Nat.pow_le_pow_right (by decide) cost),
             left := p.left, right := p.right,
             exact_sum := fun K S hp => p.exact_sum K S (sub K S hp) }⟩

end Lemmata.PerfectComm
