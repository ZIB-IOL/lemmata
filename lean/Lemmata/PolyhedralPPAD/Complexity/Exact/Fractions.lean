module

public import Lemmata.PolyhedralPPAD.Complexity.PaperMembership
public import Lemmata.PolyhedralPPAD.Complexity.PDDecMat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.Exact

open Asm PDDec Superstring.BitCode Superstring.BitCode.Poly Complexity PaperMembership

/-! ### Fraction operations -/

abbrev FractionCode := Word × Word

def Represents (p : FractionCode) (x : ℝ) : Prop :=
  0 < val p.2 ∧ (val p.1 : ℝ) / val p.2 = x

def codeMinus (p : FractionCode) : FractionCode := (wneg p.1, p.2)
def codeTimes (p q : FractionCode) : FractionCode := (wmul p.1 q.1, wmul p.2 q.2)
def codePlus (p q : FractionCode) : FractionCode :=
  (wadd (wmul p.1 q.2) (wmul q.1 p.2), wmul p.2 q.2)

variable {x y : ℝ} {p q : FractionCode}

lemma Represents.neg (h : Represents p x) : Represents (codeMinus p) (-x) := by
  refine ⟨h.1, ?_⟩
  simp only [codeMinus, val_neg, Int.cast_neg, neg_div, h.2]

lemma Represents.mul (h : Represents p x) (g : Represents q y) :
    Represents (codeTimes p q) (x*y) := by
  unfold Represents codeTimes
  simp only [val_mul, Int.cast_mul, ← div_mul_div_comm, h.2, g.2]
  exact ⟨mul_pos h.1 g.1, trivial⟩

lemma Represents.add (h : Represents p x) (g : Represents q y) :
    Represents (codePlus p q) (x+y) := by
  have hp : (val p.2 : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hq : (val q.2 : ℝ) ≠ 0 := by exact_mod_cast g.1.ne'
  simp only [Represents, codePlus, val_mul, val_add, Int.cast_add, Int.cast_mul]
  exact ⟨mul_pos h.1 g.1, by rw [← h.2, ← g.2, div_add_div _ _ hp hq, mul_comm (val q.1 : ℝ)]⟩

lemma Represents.pack (h : Represents p x) (hx : 0 ≤ x) :
    0 < bv (fracW p.1 p.2).2 ∧ (qval (fracW p.1 p.2) : ℝ) = x := by
  have hd : (0 : ℝ) < val p.2 := by exact_mod_cast h.1
  have hn : 0 ≤ val p.1 := by
    rw [← h.2, le_div_iff₀ hd, zero_mul] at hx
    exact_mod_cast hx
  constructor
  · have hh := lowBits_ok _ h.1.le
    change 0 < bv (lowBits p.2)
    exact_mod_cast (show (0 : ℤ) < bv (lowBits p.2) by rw [hh]; exact h.1)
  · rw [fracW_ok _ _ hn h.1.le, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, h.2]

section Cost
variable {α : Type} [Coded α] {f g : α → FractionCode}

@[fun_prop] theorem poly_codeMinus (hf : Poly f) : Poly (fun a => codeMinus (f a)) :=
  (PDDec.poly_neg (fst.comp hf)).pair (snd.comp hf)

@[fun_prop] theorem poly_codeTimes (hf : Poly f) (hg : Poly g) :
    Poly (fun a => codeTimes (f a) (g a)) := by unfold codeTimes; fun_prop

@[fun_prop] theorem poly_codePlus (hf : Poly f) (hg : Poly g) :
    Poly (fun a => codePlus (f a) (g a)) := by unfold codePlus; fun_prop

end Cost

end Lemmata.PolyhedralPPAD.Exact
