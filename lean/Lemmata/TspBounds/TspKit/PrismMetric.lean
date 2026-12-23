module

public import Lemmata.TspBounds.TspKit.PrismWalk
public import Lemmata.TspBounds.TspKit.TypicalMetric
public import Lemmata.TspBounds.TspKit.VariableMetric

@[expose] public section

namespace Lemmata.TspBounds

/-! Integer metrics, the bounded price of a change, and exact
pricing of every clean two-factor on a balanced profile. -/
noncomputable section
namespace Prism
open TspKit TspKit.Tariff Finset TspCount TspCount.Road
open Typical (Switch Node Route Wiring Slot Twists Link Contact Longs Shorts links checks
  Edge City physical lift Connected Clean selected phase_fit switch_card joint_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {k n : ℕ}

lemma check_rate (σ : Route k n) (w : Wiring k n) (v : Profile k n) (x : Slot k n) :
    2231 ≤ rate (plan v) ((checks σ w).src x) ∧
       rate (plan v) ((checks σ w).src x) ≤ 2466 := by
  change 2231 ≤ (top v ((w x).1,(w x).2.1) false).secondHalf ∧
    (top v ((w x).1,(w x).2.1) false).secondHalf ≤ 2466
  unfold top
  split <;> decide

lemma within (σ : Route k n) (w : Wiring k n) (v : Profile k n) :
    Bounds size 1233 (checks σ w) (plan v) (rails v) := by
  have ht (i : Node k n) :
      0 < (plan v i).arm ∧ 0 < rails v i ∧
      rails v i+(size+2)*(plan v i).arm ≤ size*(4*1233) := by
    cases i with
    | inl i =>
      simp only [plan,atFlag,rails,Sum.elim_inl,top]
      cases v i <;> decide
    | inr i =>
      change 0 < joint.arm ∧ 0 < (1:ℕ) ∧ 1+(size+2)*joint.arm ≤ size*(4*1233)
      decide
  refine ⟨by decide,fun i => (ht i).1,fun i => (ht i).2.1,fun i => (ht i).2.2,?_⟩
  rintro ⟨i,c⟩
  have ha := check_rate σ w v (i,c)
  have hb := check_rate σ w v (i,c+1)
  have he : (checks σ w).dst (i,c) = (checks σ w).src (i,c+1) := rfl
  rw [edgePrice,he]
  unfold size
  norm_num
  omega

def family [NeZero k] [NeZero n] (v : Profile k n) (σ : Route k n) {w : Wiring k n}
    (hw : Connected w) : Family (Switch k n) (City k n) (Edge k n) 4 side :=
  Tariff.family (within σ w v) Typical.key lift Typical.local_bit
    (Typical.linked σ hw) (Typical.four_degree σ w)

theorem clean_cost (v : Profile k n) (σ : Route k n) {w : Wiring k n} (y : Clean w) :
    prices (selected y) (cost v σ w) = totalBase v + 3*k*n := by
  have hp : ∀ a, rate (plan v) ((links σ).src a) + rate (plan v) ((links σ).dst a) =
      2*1233 := rate_links σ v _
  refine (clean (phase_fit σ y) hp size (rails v)).trans ?_
  have he (j : Switch k n) : face size (plan v (.inl j)) (rails v (.inl j)) =
      (plan v (.inl j)).base size := by
    simp only [plan,atFlag,rails,Sum.elim_inl,top]
    cases v j <;> rfl
  have hf (i : Typical.Joint k n) : face size (plan v (.inr i)) (rails v (.inr i)) =
      (plan v (.inr i)).base size + 1 := by norm_num [plan,atFlag,rails,Tariff.base,face,joint,size]
  simp only [totalBase,Fintype.sum_sum_type,he,hf,sum_add_distrib,sum_const,card_univ,
    joint_card,smul_eq_mul,mul_one]
  omega

def mass (k n : ℕ) := 6*k*n
def Balanced (v : Profile k n) := 5 * (∑ i, (v i).toNat) = 4 * mass k n

theorem totalPrice {v : Profile k n} (h : Balanced v) :
    (totalBase v:ℝ) = F * (mass k n:ℝ) := by
  have ha (j : Switch k n) :
      (plan v (.inl j)).base size + (666*size+832)*(v j).toNat = connector.base size := by
    simp only [plan,atFlag,Sum.elim_inl,top]
    cases v j <;> decide
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => ha j)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,switch_card,smul_eq_mul] at he
  have ht : totalBase v = (∑ j : Switch k n, (plan v (.inl j)).base size) +
      (3*k*n) * joint.base size := by
    rw [totalBase,Fintype.sum_sum_type]
    congr 1
    change (∑ _ : Typical.Joint k n, joint.base size) = _
    rw [sum_const,card_univ,joint_card,smul_eq_mul]
  have hw : 10*totalBase v = (144912*size+177044)*mass k n := by
    unfold Balanced mass at *
    simp only [mul_assoc (6:ℕ) k n,mul_assoc (3:ℕ) k n] at *
    norm_num [Tariff.base,connector,joint,size] at he ht ⊢
    omega
  have hh := congrArg (fun x : ℕ => (x:ℝ)) hw
  push_cast at hh
  unfold F
  linarith

end Prism
