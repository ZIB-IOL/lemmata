module

public import Lemmata.TspBounds.Weave.Board
public import Lemmata.TspBounds.Weighted.Conditional

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Adapted from Weighted.Signs. Derivatives of the twist and row maps. At any coordinate outside
the endpoints of the twist test the product on all its slots must be one. -/
noncomputable section
namespace Weave
open TspWeighted (ShiftLaw plus)
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

def dTwist (δ : Seed l n) (j : Switch l n) :=
  δ (.inl j.1) ^^ δ (.inr j)

def dCheck (w : Wiring l n) (δ : Seed l n) (r : Row l n) :=
  let f (c : Fin 3) := δ (control ((slots w).symm (r,c)))
  f 0 ^^ f 1 ^^ f 2

lemma twist_shift : ShiftLaw (twist (l := l) (n := n)) dTwist := by
  intro y δ; funext j
  simp only [twist,listBit,plus,dTwist]
  exact (by decide +kernel : ∀ a b c d e : Bool,
    (a ^^ (b ^^ d) ^^ (c ^^ e)) = (a ^^ b ^^ c ^^ (d ^^ e))) _ _ _ _ _

lemma check_shift (w : Wiring l n) : ShiftLaw (check w) (dCheck w) := by
  intro y δ; funext r
  have he (c : Fin 3) : rowBits w (plus y δ) (r,c) =
      (rowBits w y (r,c) ^^ δ (control ((slots w).symm (r,c)))) := by
    simp only [rowBits,activity,plus,Bool.xor_assoc]
    rw [Bool.xor_comm (δ _)]
  simp only [check,he,dCheck,plus]
  exact (by decide +kernel : ∀ a b c d e f : Bool,
    (a ^^ b ^^ (c ^^ d) ^^ (e ^^ f)) = (a ^^ c ^^ e ^^ (b ^^ d ^^ f))) _ _ _ _ _ _

def EqualSigns (w : Wiring l n) (A : Finset (Switch l n)) (S : Finset (Row l n)) :=
  ∀ δ, chi A (dTwist δ) = chi S (dCheck w δ)

lemma slots_product (w : Wiring l n) (S : Finset (Row l n)) (δ : Seed l n) :
    chi S (dCheck w δ) =
      ∏ s : Slot l n, if site w s ∈ S then sign (δ (control s)) else 1 := by
  let f (p : Port (Row l n)) :=
    if p.1 ∈ S then sign (δ (control ((slots w).symm p))) else 1
  have he (s : Slot l n) : f (slots w s) = if site w s ∈ S then sign (δ (control s)) else 1 := by
    simp only [f,Equiv.symm_apply_apply]; rfl
  simp_rw [← he]
  rw [Equiv.prod_comp (slots w) f,Fintype.prod_prod_type]
  have hs : S = univ.filter (· ∈ S) := by ext; simp
  conv => lhs; unfold chi; rw [hs,prod_filter]
  apply prod_congr rfl
  intro r _
  by_cases hr : r ∈ S <;> simp [f,hr,dCheck,sign_add,Fin.prod_univ_three,mul_assoc]

variable {w : Wiring l n} {S : Finset (Row l n)} {A : Finset (Switch l n)}

lemma EqualSigns.list (h : EqualSigns w A S) (v : Name n) :
    ¬ Odd (S.filter fun r => v ∈ labels (label w) r).card := by
  let δ : Seed l n := fun k => decide (owner k = v)
  have he : chi A (dTwist δ) = 1 := by
    apply prod_eq_one
    intro j _
    change sign (decide (j.1 = v) ^^ decide (j.1 = v)) = 1
    rw [Bool.xor_self]; rfl
  have ht := (h δ).symm.trans he
  rw [slots_product] at ht
  have hh : (∏ p ∈ allAt S, if label w p = v then (-1:ℝ) else 1) = 1 := by
    rw [show allAt S = univ.filter (fun p => p.1 ∈ S) by ext; simp [allAt],
      prod_filter,← Equiv.prod_comp (slots w)]
    refine Eq.trans ?_ ht
    apply prod_congr rfl
    intro s _
    have hl : label w (slots w s) = s.1 :=
      congrArg (fun p => p.1) ((slots w).symm_apply_apply s)
    rw [hl]
    change (if site w s ∈ S then if s.1 = v then (-1:ℝ) else 1 else 1) =
      if site w s ∈ S then sign (decide (s.1 = v)) else 1
    simp [sign]
  rw [← prod_filter,prod_const,marked (separate w)] at hh
  intro ho
  have hn := ho.neg_one_pow (α := ℝ)
  linarith

end Weave
