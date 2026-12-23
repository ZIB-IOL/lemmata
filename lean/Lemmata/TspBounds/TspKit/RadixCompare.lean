module

public import Lemmata.TspBounds.TspKit.Radix

@[expose] public section

namespace Lemmata.TspBounds

/-! Compare all digits with one natural-number operation. An extra
bit in each block is high exactly when the corresponding inequality
holds. The width includes space for carries and the total mass bound. -/
namespace TspKit.Radix
open Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {I : Type} [Fintype I] {u : I → ℕ}

def control (u : I → ℕ) (b w : ℕ) := collect (2^w) u (fun _ => 2^b)
def test (m a b : ℕ) : Bool := ((m + a - b) &&& m) == m

lemma marker {w b : ℕ} (hw : b < w) (hu : Function.Injective u)
    (a : I → ℕ) (ha : ∑ i, a i < 2^w) (i : I) :
    (collect (2^w) u a).testBit (b + w*u i) = (a i).testBit b := by
  classical
  have he := unpack (by positivity : 0 < (2:ℕ)^w) (u i) u a ha
  simp only [hu.eq_iff,sum_ite_eq',mem_univ,ite_true,digit,← pow_mul] at he
  rw [Nat.testBit_add,← he,Nat.testBit_mod_two_pow]
  simp [hw]

theorem compare {w b : ℕ} (hw : b < w) (hu : Function.Injective u)
    (hc : Fintype.card I * (2^b+2^b) < 2^w) {a z : I → ℕ}
    (ha : ∀ i, a i ≤ 2^b) (hz : ∀ i, z i ≤ 2^b)
    (h : test (control u b w) (collect (2^w) u a) (collect (2^w) u z) = true) :
    ∀ i, z i ≤ a i := by
  let v (i) := 2^b + a i - z i
  have hc' (f : I → ℕ) (hf : ∀ i, f i ≤ 2^b+2^b) : ∑ i, f i < 2^w := by
    refine (sum_le_sum (s := univ) (fun i _ => hf i)).trans_lt ?_
    simpa [sum_const] using hc
  have hm := hc' (fun _ => 2^b) (fun _ => Nat.le_add_right _ _)
  have hv := hc' v (fun i => (Nat.sub_le _ _).trans (Nat.add_le_add_left (ha i) _))
  have he : control u b w + collect (2^w) u a - collect (2^w) u z = collect (2^w) u v := by
    apply Nat.sub_eq_of_eq_add
    simp only [collect,control,← sum_add_distrib,← add_mul]
    refine sum_congr rfl fun i _ => ?_
    have hi := hz i
    unfold v
    exact congrArg (· * (2^w)^u i) (by omega)
  rw [test,beq_iff_eq,he] at h
  intro i
  have ht := congrArg (fun x : ℕ => x.testBit (b+w*u i)) h
  simp only [control,Nat.testBit_and,marker hw hu v hv i,marker hw hu _ hm i,
    Nat.testBit_two_pow_self,Bool.and_true] at ht
  by_contra! hne
  have hi := hz i
  have hh : v i < 2^b := by unfold v;omega
  rw [Nat.testBit_lt_two_pow hh] at ht
  contradiction

end TspKit.Radix
