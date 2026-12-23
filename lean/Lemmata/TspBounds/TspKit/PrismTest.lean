module

public import Lemmata.TspBounds.TspKit.PrismSigns
public import Lemmata.TspBounds.TspKit.SplitTrial

@[expose] public section

namespace Lemmata.TspBounds

/-! A bounded function of nine list labels and five row signs.
The test works simultaneously for every assignment of labels. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Real
open scoped BigOperators Classical
open Typical (Row Slot Switch Contact Wiring Twists affine Connected)
open Weave (Color Name name_card)
set_option synthInstance.maxSize 4096
variable {l n : ℕ} {V : Type}

abbrev Question (V : Type) := (Fin 6 → V) → (Color → V) → Signs → ℝ
abbrev Data (V : Type) (n : ℕ) := Name n → V

def leftAt (D : Draw l n) (z : Data V n) (i : Row l n) (a : Fin 6) := z (D.1 (i,a)).1
def rightAt (D : Draw l n) (z : Data V n) (i : Row l n) (c : Color) := z (D.2 (i,c)).1
def signals (D : Draw l n) (y : Twists (5*l) n) := grouped l n (affine (wire D) y)

namespace Test
variable (f : Question V)
def bounded := ∀ a b z, |f a b z| ≤ RowTest.height
def center (z : Data V n) :=
  𝔼 a : Fin 6 → Name n, 𝔼 b : Color → Name n, 𝔼 s, f (z ∘ a) (z ∘ b) s
def charge (z : Data V n) (a : Fin 6 → V) (b : Color → V) (s : Signs) :=
  RowTest.heat*(f a b s-center f z-RowTest.tol)
def debit (D : Draw l n) (y : Twists (5*l) n) (z : Data V n) :=
  ∑ i, f (leftAt D z i) (rightAt D z i) (signals D y i)
def standard (D : Draw l n) (y : Twists (5*l) n) :=
  ∀ z, debit f D y z ≤ (4*(l:ℝ)*n)*(center f z+RowTest.tol)
def spike (D : Draw l n) (y : Twists (5*l) n) (z : Data V n) : ℝ :=
  if Connected (wire D) then
    exp (∑ i, charge f z (leftAt D z i) (rightAt D z i) (signals D y i)) else 0
def unit (z : Data V n) (a : Fin 6 → V) (b : Color → V) :=
  𝔼 s, exp (charge f z a b s)
def trial (D : Draw l n) (z : Data V n) :=
  ∏ i, unit f z (leftAt D z i) (rightAt D z i)

lemma spike_nn (D : Draw l n) (y : Twists (5*l) n) (z : Data V n) :
    0 ≤ spike f D y z := by unfold spike; split <;> simp [exp_pos,le_of_lt]
lemma unit_nn (z : Data V n) (a b) : 0 ≤ unit f z a b :=
  expect_nonneg fun _ _ => (exp_pos _).le
lemma trial_nn (D : Draw l n) (z : Data V n) : 0 ≤ trial f D z :=
  prod_nonneg fun _ _ => unit_nn _ _ _ _

lemma twist_average (D : Draw l n) (z : Data V n) :
    (𝔼 y, spike f D y z) ≤ 2*trial f D z := by
  by_cases h : Connected (wire D)
  · simp only [spike,h,ite_true,Real.exp_sum]
    exact independent_packets h (fun i s => exp (charge f z (leftAt D z i) (rightAt D z i) s))
      fun _ _ => (exp_pos _).le
  simp only [spike,h,ite_false,Fintype.expect_const]
  exact mul_nonneg (by norm_num) (trial_nn _ _ _)

lemma independent [NeZero n] (hf : bounded f) (z : Data V n) :
    (𝔼 a : Fin 6 → Name n, 𝔼 b : Color → Name n, unit f z (z ∘ a) (z ∘ b)) ≤
      exp (-RowTest.save) := by
  let g (x : (Fin 6 → Name n) × (Color → Name n) × Signs) := f (z ∘ x.1) (z ∘ x.2.1) x.2.2
  have he := RowTest.small g (fun x => hf _ _ _)
  simp only [mean_pair,g] at he
  exact he

variable [Fintype V]
def inflation (V : Type) [Fintype V] (l n : ℕ) :=
  Histogram.extra (Row l n) (Fin 6) Color V
def alarm (D : Draw l n) (y : Twists (5*l) n) := ∑ z : Data V n, spike f D y z
def budget (V : Type) [Fintype V] (l n : ℕ) :=
  (Fintype.card V:ℝ)^(3*n)*(2*(inflation V l n*exp (-RowTest.save)^(4*l*n)))

lemma alarm_nn (D : Draw l n) (y : Twists (5*l) n) : 0 ≤ alarm f D y :=
  sum_nonneg fun _ _ => spike_nn _ _ _ _

lemma below {D : Draw l n} {y : Twists (5*l) n} (h : Connected (wire D))
    (ha : alarm f D y < 1) : standard f D y := by
  intro z
  have he := (single_le_sum (f := spike f D y) (fun _ _ => spike_nn _ _ _ _) (mem_univ z)).trans_lt ha
  rw [spike,ite_eq_left h] at he
  have ht := exp_lt_one_iff.mp he
  simp only [charge,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] at ht
  have := neg_of_mul_neg_right ht RowTest.heat_pos.le
  unfold debit
  linarith



lemma assignment [NeZero l] [NeZero n] (hf : bounded f) (z : Data V n) :
    (𝔼 D : Draw l n, trial f D z) ≤ inflation V l n * exp (-RowTest.save)^(4*l*n) := by
  have ha : Fintype.card (Row l n × Fin 6) = Fintype.card (Switch (4*l) n) :=
    Fintype.card_congr (Classical.choice (inferInstance : Nonempty (Shuffle l n)))
  have hb : Fintype.card (Row l n × Color) = Fintype.card (Contact l n) :=
    Fintype.card_congr (Classical.choice (inferInstance : Nonempty (Wiring l n)))
  have he := Histogram.two_draws ha hb (unit f z) (unit_nn f z)
    (z ∘ Prod.fst) (z ∘ Prod.fst)
  simp only [Function.comp_assoc] at he
  rw [Histogram.uniform_names (J := Typical.Arc (4*l)) (L := Typical.Seat l) (unit f z) z,Fintype.card_fin] at he
  refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (independent f hf z) _) ?_)
  · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => unit_nn _ _ _ _
  unfold Histogram.extra
  positivity

theorem estimate [NeZero l] [NeZero n] (hf : bounded f) :
    (𝔼 D : Draw l n, 𝔼 y, alarm f D y) ≤ budget V l n := by
  have h (z : Data V n) : (𝔼 D : Draw l n, 𝔼 y, spike f D y z) ≤
      2*(inflation V l n*exp (-RowTest.save)^(4*l*n)) := by
    refine (expect_le_expect (fun D _ => twist_average f D z)).trans ?_
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (assignment f hf z) (by norm_num)
  simp only [alarm,expect_sum_comm]
  refine (sum_le_sum (fun z _ => h z)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,name_card,Nat.cast_pow]
  rfl

end Test
end Prism
