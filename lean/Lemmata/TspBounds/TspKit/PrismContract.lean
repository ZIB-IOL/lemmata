module

public import Lemmata.TspBounds.TspKit.PrismPack
public import Lemmata.TspBounds.TspKit.PrismKnots

@[expose] public section

namespace Lemmata.TspBounds

/-! A direct integer contraction. Every slot is rounded upwards
by adding one less than the denominator and dropping 32 bits. -/
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {n : ℕ}

def cap (n : ℕ) : ℕ := 2^(48-n)
def Raw (f : Cell n → ℕ) := ∀ z, f z ≤ cap n
def dot (i : A) (f : Cell (n+1) → ℕ) (z : Cell n) :=
  factor i 0 * f (putFirst 0 z) + factor i 1 * f (putFirst 1 z) +
    factor i 2 * f (putFirst 2 z)
def raised (i : A) (f : Cell (n+1) → ℕ) (z : Cell n) := dot i f z + (inner-1)
def combine (i : A) (f : Cell (n+1) → ℕ) (z : Cell n) := raised i f z / inner
def rep (n x : ℕ) := x*ones radix (size n)
def mix (n : ℕ) (i : A) (v : ℕ) :=
  let t := fun k => Nat.mul (factor i k) (slice n k v)
  let a := Nat.add (Nat.add (t 0) (t 1)) (t 2)
  let b := Nat.add a (rep n (inner-1))
  Nat.land (Nat.shiftRight b 32) (rep n (2^96-1))

lemma cap_le (n) : cap n ≤ 2^48 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
lemma cap_eq (hn : n < 6) : cap n = 2*cap (n+1) := by
  unfold cap
  rw [← pow_succ',show 48-(n+1)+1 = 48-n by omega]
lemma small (hn : n ≤ 6) (f : Cell n → ℕ) (h : ∀ z, f z ≤ 2^96) :
    ∑ z, f z < radix := by
  apply sum_lt h
  rw [card_cell,size]
  have hh : (3:ℕ)^n ≤ 3^6 := Nat.pow_le_pow_right (by decide) hn
  unfold radix
  omega

lemma raw_small {f : Cell n → ℕ} (hn : n ≤ 6) (h : Raw f) :
    ∑ z, f z < radix :=
  small hn f (fun z => (h z).trans ((cap_le _).trans (by decide)))

lemma dot_le {f : Cell (n+1) → ℕ} (hn : n < 6) (h : Raw f) (i z) :
    dot i f z ≤ cap n*inner := by
  have he (k) := Nat.mul_le_mul_left (factor i k) (h (putFirst k z))
  refine (Nat.add_le_add (Nat.add_le_add (he 0) (he 1)) (he 2)).trans ?_
  rw [← add_mul,← add_mul,cap_eq hn]
  exact (Nat.mul_le_mul_right _ (factor_sum i)).trans_eq (by ring)

lemma combine_raw {f : Cell (n+1) → ℕ} (hn : n < 6) (h : Raw f) (i) :
    Raw (combine i f) := by
  intro z
  apply Nat.le_of_lt_succ
  rw [combine,Nat.div_lt_iff_lt_mul (by decide : 0 < inner),raised,Nat.succ_mul]
  have hh := dot_le hn h i z
  have hi : 0 < inner := by decide
  omega

lemma combine_up (i : A) (f : Cell (n+1) → ℕ) (z) :
    dot i f z ≤ combine i f z * inner := by
  have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < inner)).mp
    (Nat.lt_succ_self (raised i f z / inner))
  rw [Nat.succ_mul,raised] at hh
  have hi : 0 < inner := by decide
  unfold combine raised
  omega

lemma rep_eq (n x : ℕ) : rep n x = pack (fun _ : Cell n => x) :=
  (full_const (full n) (by decide : 1 < radix) x).symm

lemma mix_eq (hn : n < 6) {f : Cell (n+1) → ℕ} (h : Raw f) (i) :
    mix n i (pack f) = pack (combine i f) := by
  have hs := raw_small (show n+1 ≤ 6 from hn) h
  have hd : ∑ z, raised i f z < radix := by
    refine small hn.le _ fun z => ?_
    have he := (dot_le hn h i z).trans (Nat.mul_le_mul_right _ (cap_le _))
    exact (Nat.add_le_add_right he (inner-1)).trans (by decide)
  have he : ∑ _ : Cell n, ((2:ℕ)^(128-32)-1) < 2^128 :=
    small hn.le _ (fun _ => by decide)
  change (((factor i 0 * slice n 0 (pack f) + factor i 1 * slice n 1 (pack f) +
    factor i 2 * slice n 2 (pack f) + rep n (inner-1)) >>> 32) &&& rep n (2^96-1)) = _
  rw [slice_spec _ hs,slice_spec _ hs,slice_spec _ hs,rep_eq,rep_eq]
  simp only [pack,collect_mul,collect_add]
  exact slide (by decide : 0 < 128) (by decide : 32 ≤ 128) (full n).inj hd he

end Prism.Tensor.Pack
