module

public import Lemmata.TspBounds.TspKit.VariableCharge
public import Lemmata.TspBounds.Weave.Board

@[expose] public section

namespace Lemmata.TspBounds

/-! On an empty triangle pay for a touching tree. All edge counts
have the same parity. Three odd edges permit any two of the edges to
serve as that tree. On a nonempty triangle use the actual degrees. -/
noncomputable section
namespace TspKit.Tariff.Row
open Finset
open Weave (Color)
variable (p : Color → ℕ)

def degree (c : Color) := p c + p (c-1)
def Empty := p 0 % 2 = p 1 % 2 ∧ p 1 % 2 = p 2 % 2
instance : Decidable (Empty p) := by unfold Empty; infer_instance

def assigned (c : Color) := if Empty p then 0 else degree p c

def retained (c : Color) :=
  if Empty p then
    if p 0 % 2 = 0 then if 0 < p c then 1 else 0
    else if c = 2 then 0 else 1
  else 0

lemma empty_degree : Empty p ↔ ∀ c, degree p c % 2 = 0 := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]
  change Empty p ↔ (p 0+p 2)%2 = 0 ∧ (p 1+p 0)%2 = 0 ∧
    (p 2+p 1)%2 = 0 ∧ (∀ _ : Fin 0, _)
  simp only [Empty,Fin.forall_fin_zero,and_true]
  omega

lemma extend (c : Color) :
    degree p c % 2 = assigned p c ∨
    degree p c % 2 + 2 ≤ assigned p c ∧ ¬Empty p := by
  unfold assigned
  split
  next h => exact Or.inl ((empty_degree p).mp h c)
  next h =>
    by_cases hp : degree p c < 2
    · exact Or.inl (Nat.mod_eq_of_lt hp)
    exact Or.inr ⟨by omega,h⟩

lemma stable (f : Color → Prop) (hz : ∀ c, f c → assigned p c = 0)
    (hs : ∀ c, 0 < retained p c → (f c ↔ f (c+1)))
    (c : Color) (hc : 0 < p c) : f c ↔ f (c+1) := by
  by_cases he : Empty p
  · by_cases ht : p 0 % 2 = 0
    · exact hs c (by simp [retained,he,ht,hc])
    by_cases h : c = 2
    · have h₀ : f 0 ↔ f 1 := hs 0 (by simp [retained,he,ht])
      have h₁ : f 1 ↔ f 2 := hs 1 (by simp [retained,he,ht])
      subst c
      exact (h₀.trans h₁).symm
    exact hs c (by simp [retained,he,ht,h])
  have ha (d) (hd : f d) : p d+p (d-1) = 0 := by
    simpa [assigned,he,degree] using hz d hd
  refine iff_of_false (fun h => ?_) (fun h => ?_)
  · have := ha c h; omega
  · have := ha _ h
    rw [add_sub_cancel_right] at this
    omega

lemma budget {u v : ℕ} (hm : 4*u ≤ 3*v) (w : Color → ℕ) (hw : ∀ c, v ≤ w c) :
    (∑ c, assigned p c * w c) + 4*u*(∑ c, retained p c) ≤ ∑ c, degree p c * w c := by
  by_cases he : Empty p
  · simp only [assigned,he,ite_true,zero_mul,sum_const_zero,zero_add]
    have hb : (∑ c, degree p c) * v ≤ ∑ c, degree p c * w c := by
      rw [sum_mul]
      exact sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hw c)
    refine le_trans ?_ hb
    have hd : (∑ c, degree p c) = 2 * ∑ c, p c := by
      rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change (p 0+p 2)+(p 1+p 0)+(p 2+p 1)=2*(p 0+p 1+p 2)
      omega
    rw [hd]
    by_cases ho : p 0 % 2 = 0
    · have h₂ : 2 * ∑ c, retained p c ≤ ∑ c, p c := by
        rw [mul_sum]
        refine sum_le_sum fun c _ => ?_
        have h₀ : p c % 2 = 0 := by
          unfold Empty at he
          fin_cases c <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega
        simp only [retained,he,ho,ite_true]
        split <;> omega
      nlinarith [Nat.mul_le_mul_right v h₂,Nat.mul_le_mul_right (∑ c, retained p c)
        (show u ≤ v by omega)]
    have h₀ : 3 ≤ ∑ c, p c := by
      unfold Empty at he
      rw [Fin.sum_univ_three]
      omega
    have h₁ : (∑ c, retained p c) = 2 := by
      rw [Fin.sum_univ_three]
      norm_num [retained,he,ho]
    rw [h₁]
    nlinarith [Nat.mul_le_mul_right v h₀]
  simp [assigned,retained,he]

end TspKit.Tariff.Row
