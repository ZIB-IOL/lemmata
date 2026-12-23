module

public import Lemmata.TspBounds.TspKit.RadixBit

@[expose] public section

namespace Lemmata.TspBounds

/-! A sequence of equal-width fields indexed by a finite type.
The layout records that every address occurs once. -/
namespace TspKit.Radix
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [Fintype J] {u : I → ℕ} {m n B w : ℕ}

structure Full (u : I → ℕ) (n : ℕ) : Prop where
  inj : Function.Injective u
  lt : ∀ i, u i < n
  full : Fintype.card I = n

def ones (B n : ℕ) := (B^n-1)/(B-1)

lemma geom (h : 1 < B) (n) : (∑ i ∈ range n, B^i) * (B-1) + 1 = B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_mul,add_right_comm,ih,mul_comm (B^n),← one_add_mul,
      Nat.add_sub_of_le h.le,pow_succ']

lemma full_const (hu : Full u n) (h : 1 < B) (x : ℕ) :
    collect B u (fun _ => x) = x*ones B n := by
  let f (i : I) : Fin n := ⟨u i,hu.lt i⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j he => ?_,by simp [hu.full]⟩
    exact hu.inj (congrArg Fin.val he)
  have he : (∑ i, B^(u i)) = ∑ j ∈ range n, B^j :=
    (Fintype.sum_equiv (Equiv.ofBijective f hf) _ (fun j => B^j.val)
      (fun i => rfl)).trans (Fin.sum_univ_eq_sum_range (fun j => B^j) n)
  rw [collect,← mul_sum,he,ones,← geom h n,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < B-1)]

lemma collect_add (u : I → ℕ) (f g : I → ℕ) :
    collect B u f + collect B u g = collect B u (fun i => f i + g i) := by
  simp [collect,add_mul,sum_add_distrib]

lemma collect_mul (u : I → ℕ) (f : I → ℕ) (x : ℕ) :
    x*collect B u f = collect B u (fun i => x*f i) := by
  simp [collect,mul_sum,mul_assoc]

lemma sum_lt {f : I → ℕ} (h : ∀ i, f i ≤ m) (hm : Fintype.card I * m < B) :
    ∑ i, f i < B :=
  (sum_le_sum (s := univ) (fun i _ => h i)).trans_lt (by simpa using hm)

lemma below {f : I → ℕ} (hb : 0 < B) (hu : ∀ i, u i < n) (hf : ∑ i, f i < B) :
    collect B u f < B^n := by
  simpa only [collect,hu,ite_true] using lower hb n u f hf

lemma rows {f : Fin m → I → ℕ} (hb : 0 < B) (hu : ∀ i, u i < n)
    (hf : ∑ j, ∑ i, f j i < B) (j : Fin m) :
    digit (B^n) j.val (∑ k : Fin m, ∑ i, f k i * B^(u i+n*k.val)) =
    collect B u (f j) := by
  have he : (∑ k : Fin m, ∑ i, f k i * B^(u i+n*k.val)) =
      collect (B^n) Fin.val (fun k => collect B u (f k)) := by
    simp [collect,← pow_mul,pow_add,sum_mul,mul_assoc]
  have hl : ∑ k, collect B u (f k) < B^n := by
    apply lt_of_eq_of_lt _ (below hb hu (f := fun i => ∑ k, f k i) (by rwa [sum_comm]))
    simp only [collect,sum_mul]
    exact sum_comm
  rw [he,unpack (pow_pos hb _) _ _ _ hl]
  simp [Fin.val_inj]

end TspKit.Radix
