module

public import Lemmata.TspBounds.TspKit.PrismTally

@[expose] public section

namespace Lemmata.TspBounds

/-! A checked row stores an exact count and a certified upper bound on
the total log charge. Both quantities are recovered with no carries. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix Mirror
open scoped BigOperators
set_option maxHeartbeats 650000

abbrev Input := WordT 6 × WordC
def typeT (z : Input) := DigitWord.code 8 z.1
def typeC (z : Input) := rimIndex z.2
def batch (m : ℕ) (j : J) := univ.filter (fun z : Input => typeT z = m ∧ typeC z = j)
def field (r : Checked) (j : J) := digit space j.val r.storage
def number (r : Checked) (j : J) := field r j / mark
def totalLog (r : Checked) (j : J) := field r j % mark

lemma input_card : Fintype.card Input = 32768000 := by
  simp [Input,WordT,WordC,Rim,A,C,Weave.Color]

lemma batch_sum {M : Type} [AddCommMonoid M] (m j) (f : Input → M) :
    ∑ z ∈ batch m j, f z =
    ∑ x ∈ Mirror.inside m, ∑ t ∈ batchR j, f (x,triples t) := by
  rw [batch,sum_filter,Fintype.sum_prod_type,Mirror.inside,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp triples]
  by_cases h : DigitWord.code 8 x = m <;> simp [typeT,typeC,h,batchR,sum_filter]

lemma batch_card (m j) :
    (batch m j).card = (Mirror.inside m).card * (batchR j).card := by
  simpa using batch_sum m j (fun _ => (1 : ℕ))

lemma batch_card_le (m j) : (batch m j).card ≤ 32768000 :=
  (card_le_univ _).trans_eq input_card

lemma subtotal_le (m j) : Mirror.subtotal m j ≤ (batch m j).card * PacketLog.top := by
  rw [Mirror.subtotal,batch_card,← votes_sum,sum_mul,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Mirror.bounded_le _ _)

lemma subtotal_lt (m j) : Mirror.subtotal m j < mark :=
  (subtotal_le _ _).trans_lt ((Nat.mul_le_mul_right _ (batch_card_le _ _)).trans_lt (by decide +kernel))

def payload (m : ℕ) (j : J) := Mirror.subtotal m j + (batch m j).card * mark

lemma payload_eq (m j) : payload m j =
    ∑ x ∈ Mirror.inside m, votes x * Mirror.letter (Mirror.packed x) j := by
  simp only [payload,Mirror.letter,Mirror.subtotal,Nat.mul_add,sum_add_distrib,← sum_mul,batch_card,votes_sum,
    ← mul_assoc]
  rw [add_comm]

lemma result_collect (m) : result m = collect space Fin.val (payload m) := by
  rw [result,sweep_eq _ (by decide),← sum_filter]
  change ∑ x ∈ Mirror.inside m, finish x (Mirror.packed x) = _
  simp only [finish_eq,columns_eq,collect,payload_eq,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma payloads_lt (m) : ∑ j, payload m j < space := by
  have hh (j) : payload m j ≤ 32768000 * (PacketLog.top + mark) := by
    refine le_trans (Nat.add_le_add_right (subtotal_le m j) _) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_right _ (batch_card_le m j)
  refine lt_of_le_of_lt (sum_le_sum (fun j _ => hh j)) ?_
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
  decide +kernel

lemma field_eq (r : Checked) (j : J) :
    field r j = Mirror.subtotal r.code j + (batch r.code j).card * mark := by
  rw [field,← r.ok,result_collect,unpack (by decide : 0 < space) _ _ _ (payloads_lt _)]
  simp [Fin.val_inj,payload]

lemma number_eq (r j) : number r j = (batch r.code j).card := by
  rw [number,field_eq,Nat.add_mul_div_right _ _ (by decide : 0 < mark),
    Nat.div_eq_of_lt (subtotal_lt _ _),zero_add]

lemma totalLog_eq (r j) : totalLog r j = Mirror.subtotal r.code j := by
  rw [totalLog,field_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (subtotal_lt _ _)]

end Prism.Tensor.Pack
