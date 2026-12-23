module

public import Lemmata.TspBounds.TspKit.Radix

@[expose] public section

namespace Lemmata.TspBounds

/-! A histogram encoded in base B. The only required size condition
is that the word be shorter than B. -/
namespace TspKit.DigitWord
open Finset Radix
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n k B : ℕ}

def code (B : ℕ) (x : Fin n → Fin k) := ∑ j, B^(x j).val
def mon {M : Type} [CommMonoid M] (B m : ℕ) (p : Fin k → M) :=
  ∏ i, p i ^ digit B i.val m

lemma at_cons (B) (i : Fin k) (x : Fin n → Fin k) :
    code B (Fin.cons i x) = B^i.val+code B x := by
  simp only [code,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma read (hn : n < B) (x : Fin n → Fin k) (i : Fin k) :
    digit B i.val (code B x) = ∑ j, if x j = i then 1 else 0 := by
  have he : code B x = collect B (fun j => (x j).val) (fun _ => 1) := by
    simp [code,collect]
  rw [he,unpack (by omega) _ _ _ (by simpa using hn)]
  simp [Fin.val_inj]

lemma used (hn : n+1 < B) (i : Fin k) (x : Fin n → Fin k) :
    0 < digit B i.val (code B (Fin.cons i x)) := by
  rw [read hn,Fin.sum_univ_succ]
  simp

lemma mon_eq {M : Type} [CommMonoid M] (hn : n < B) (x : Fin n → Fin k) (p : Fin k → M) :
    mon B (code B x) p = ∏ j, p (x j) := by
  simp only [mon,read hn,← prod_pow_eq_pow_sum]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  have hh (i : Fin k) : p i ^ (if x j = i then 1 else 0 : ℕ) =
      if x j = i then p i else 1 := by split <;> simp
  simp only [hh,prod_ite_eq,mem_univ,ite_true]

lemma mon_nn {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (B m) : 0 ≤ mon B m p :=
  prod_nonneg fun i _ => pow_nonneg (hp i) _

end TspKit.DigitWord
