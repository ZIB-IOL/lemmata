module

public import Lemmata.TspBounds.TspKit.PrismPaperGrid
public import Lemmata.TspBounds.TspKit.PrismLevelsTest
public import Lemmata.TspBounds.TspKit.BernsteinAverage

@[expose] public section

namespace Lemmata.TspBounds

/-! Interface between the independent packed evaluator and the
coefficient polynomial. In particular neither the code order nor
the number of words for a histogram is trusted. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Finset Bernstein
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Rows := ℕ → Checked
def which (W : Rows) : Table := fun i => W i.val
def testColumn (r : Checked) (i j : ℕ) :=
  let v := Nat.land (Nat.shiftRight r.storage (Nat.mul 104 j)) (2^104-1)
  let n := Nat.shiftRight v 72
  let t := Nat.land v (2^72-1)
  Nat.beq n (Nat.mul (x6.mult i) (y3.mult j)) &&
  Nat.ble (Nat.add (Nat.mul 180 t) (Nat.mul gamma n))
    (Nat.mul (Nat.add (Nat.add (fee i j) extra) (Nat.mul 180 bias)) n)
def testRow (W : Rows) (i : ℕ) :=
  Nat.beq (W i).code (x6.code i) && FiniteCheck.every 35 (testColumn (W i) i)
def Aligned (W : Rows) := FiniteCheck.Holds 0 1716 (testRow W)
def tablePoly (p : Law A) (q : Law C) :=
  Bernstein.mean x6 y3 p q (fun i j => decode (fee i.val j.val))

lemma column_spec (r i) (j : J) (h : testColumn r i j.val = true) :
    number r j = x6.mult i * y3.mult j.val ∧ close r j (fee i j.val) := by
  have he : Nat.land (Nat.shiftRight r.storage (Nat.mul 104 j.val)) (2^104-1) = field r j := by
    change ((r.storage >>> (104*j.val)) &&& (2^104-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  have hn : Nat.shiftRight (field r j) 72 = number r j := Nat.shiftRight_eq_div_pow _ _
  have ht : Nat.land (field r j) (2^72-1) = totalLog r j := Nat.and_two_pow_sub_one_eq_mod _ _
  simp only [testColumn,he,hn,ht,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  exact h

variable {W : Rows}
lemma Aligned.tags (h : Aligned W) (i : I) : (which W i).code = x6.code i.val :=
  Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp (FiniteCheck.finish h i)).1
lemma Aligned.columns (h : Aligned W) (i : I) (j : J) :
    number (which W i) j = x6.mult i.val * y3.mult j.val ∧
    close (which W i) j (fee i.val j.val) :=
  column_spec _ _ _ (FiniteCheck.atFin ((Bool.and_eq_true _ _).mp (FiniteCheck.finish h i)).2 j)

lemma Aligned.covers (h : Aligned W) : Covers (which W) := by
  refine ⟨fun i j he => x6_inj ((h.tags i).symm.trans (he.trans (h.tags j))),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [count,fun i j => (h.columns i j).1,← mul_sum,← sum_mul,x6_total,y3_total]
  decide

lemma Aligned.matching (h : Aligned W) (p q) (f : Index → ℝ) :
    expected (which W) p q f = Bernstein.mean x6 y3 p q (fun i j => f (i,j)) := by
  rw [expected,Fintype.sum_prod_type,Bernstein.mean]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [exponent,count,(h.columns i j).1,h.tags,Level.w,y3_codes,Nat.cast_mul]
  ring

lemma Aligned.normal (h : Aligned W) (p q) : UnitMass x6 y3 p q :=
  (h.matching p q (fun _ => 1)).symm.trans (h.covers.constant p q 1)

theorem Aligned.bound (h : Aligned W) (p q) :
    2/15*polynomial T U p q ≤ tablePoly p q + gap := by
  have he := table_estimate h.covers (V := values) (fun k => (h.columns k.1 k.2).2) p q
  rw [h.matching] at he
  exact he

end Prism.Tensor.Pack
