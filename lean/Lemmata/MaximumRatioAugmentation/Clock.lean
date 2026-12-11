module

public import Lemmata.MaximumRatioAugmentation.Binary
public import Lemmata.MaximumRatioAugmentation.LowerRows

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

def bwidth (m : ℕ) := m.log2+3
def U (m q : ℕ) := bwidth m+2*(q-1)
def shift (q μ : ℕ) := 2*(q-1-μ)
def z (m t : ℕ) := 4*m-t
def tailNat (m q μ t : ℕ) := z m t * 2^(shift q μ)
def tail (m q μ t : ℕ) := binary (U m q) (tailNat m q μ t)
def pop (m a : ℕ) := ones (binary (bwidth m) a)
def poly (m t : ℕ) : ℤ := t*(2*(m:ℤ)+t)
def offset (m t : ℕ) : ℤ := poly m t + pop m m - pop m (z m t)
def cut (m t : ℕ) := (offset m t).toNat

lemma clock_fits (m t : ℕ) : z m t < 2^(bwidth m) := by
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  rw [← Nat.log2_eq_log_two] at hw
  rw [bwidth,show m.log2+3=(m.log2+1)+2 by omega,pow_add]; unfold z; omega

private lemma removed_width {a b k l : ℕ} (hab:a≤b) (hk:k<2^a) (hl:l<2^a) :
    removed (binary b k) (binary b l) = removed (binary a k) (binary a l) := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have he (v:ℕ) (hv:v<2^a) : v.testBit b=false := Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hab))
    calc removed (binary (b+1) k) (binary (b+1) l) = removed (binary b k) (binary b l) := by
           unfold removed; rw [Fin.sum_univ_castSucc]; simp [binary,he k hk,bit]; rfl
         _ = _ := ih

private lemma removed_shift (b k a d : ℕ) :
    removed (binary (b+k) (a*2^k)) (binary (b+k) (d*2^k)) = removed (binary b a) (binary b d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,binary_removed_succ,bit_testBit_zero,bit_testBit_zero]
    simpa [pow_succ,←Nat.mul_assoc] using ih

lemma tail_bound (m q μ t : ℕ) : tailNat m q μ t < 2^(U m q) := by
  have hs : bwidth m+shift q μ≤U m q := by unfold U shift; omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hs)
  rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (clock_fits m t) (by positivity)

lemma removed_packed (m q μ a b : ℕ) (ha:a<2^bwidth m) (hb:b<2^bwidth m) :
    removed (binary (U m q) (a*2^shift q μ)) (binary (U m q) (b*2^shift q μ)) =
      removed (binary (bwidth m) a) (binary (bwidth m) b) := by
  have hs : bwidth m+shift q μ≤U m q := by unfold U shift; omega
  rw [removed_width hs (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right ha (by positivity))
    (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hb (by positivity)),removed_shift]

lemma ones_zero_removed (b a : ℕ) : ones (binary b a) = removed (binary b a) (binary b 0) := by
  simp [ones,removed,binary,bit]

lemma tail_pop (m q μ t : ℕ) : ones (tail m q μ t) = pop m (z m t) := by
  have he := removed_packed m q μ (z m t) 0 (clock_fits ..) (by positivity)
  simpa [tail,tailNat,pop,ones_zero_removed] using he

lemma pop_four (m : ℕ) : pop m (4*m)=pop m m := by
  let b := m.log2+1
  have hm : m<2^b := by simpa [b,Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) m
  have h4 : bwidth m=b+2 := by rfl
  have hh := removed_shift b 2 m 0
  have hw := removed_width (b:=bwidth m) (a:=b) (by dsimp [b,bwidth]; omega) hm (by positivity : 0<2^b)
  simp only [pop,ones_zero_removed,h4]; norm_num [mul_comm] at hh; rw [←h4] at *; dsimp [b] at *
  simpa [h4,mul_comm] using hh.trans (by simpa [h4] using hw.symm)

lemma pop_bounds (m a : ℕ) : 0≤pop m a ∧ pop m a≤bwidth m := by
  constructor
  · unfold pop ones; apply sum_nonneg; intro i _; cases h : (binary (bwidth m) a) i <;> simp [bit]
  · calc pop m a ≤ ∑ _i : Fin (bwidth m), (1:ℤ) := by
           unfold pop ones; apply sum_le_sum; intro i _; cases h : (binary (bwidth m) a) i <;> simp [bit]
         _ = _ := by simp

lemma offset_zero (m : ℕ) : offset m 0 = 0 := by simp [offset,poly,z,pop_four]
lemma offset_strict {m t u : ℕ} (hm : 12≤m) (htu:t<u) : offset m t<offset m u := by
  have hu := (pop_bounds m (z m u)).2
  have ht := (pop_bounds m (z m t)).1
  have hb : (bwidth m:ℤ) ≤ m+3 := by exact_mod_cast Nat.add_le_add_right (Nat.log2_le_self m) 3
  have hpos : (t:ℤ)+1≤u := by exact_mod_cast htu
  dsimp [offset,poly]
  nlinarith [mul_nonneg (show (0:ℤ)≤u-t-1 by omega) (show (0:ℤ)≤2*m+t+u by positivity)]
lemma cut_cast {m : ℕ} (hm:12≤m) (t : ℕ) : (cut m t:ℤ)=offset m t := by
  apply Int.toNat_of_nonneg
  cases t with
  | zero => rw [offset_zero]
  | succ t => simpa [offset_zero] using (offset_strict hm (Nat.zero_lt_succ t)).le
lemma cut_mono {m t u : ℕ} (hm:12≤m) (htu:t<u) : cut m t<cut m u := by
  have := offset_strict hm htu; rw [←cut_cast hm t,←cut_cast hm u] at this; exact_mod_cast this
lemma cut_zero (m : ℕ) : cut m 0=0 := by simp [cut,offset_zero]
lemma cut_end (m : ℕ) : cut m (H m)=width m := by
  have hz : z m (H m)=m := by dsimp [z,H]; omega
  have he : offset m (H m) = (width m:ℤ) := by rw [offset,hz]; simp [poly,H,width]; ring
  simp [cut,he]
lemma cut_le {m t : ℕ} (hm:12≤m) (ht:t≤H m) : cut m t ≤ width m := by
  rcases lt_or_eq_of_le ht with h|rfl
  · exact (cut_mono hm h).le.trans (cut_end m).le
  · exact (cut_end m).le

lemma removed_within {m q μ t u : ℕ} :
    removed (tail m q μ t) (tail m q μ u) = removed (binary (bwidth m) (z m t)) (binary (bwidth m) (z m u)) :=
  removed_packed m q μ _ _ (clock_fits ..) (clock_fits ..)

lemma removals_pos {m q μ ν t u : ℕ} (h : tailNat m q ν u < tailNat m q μ t) :
    1 ≤ removed (tail m q μ t) (tail m q ν u) := by
  apply removed_pos_of_objective_drop (fun i => (2:ℤ)^i.val) (by intro; positivity)
  simpa [tail,binary_objective _ _ (tail_bound ..)] using (show (tailNat m q ν u:ℤ)<tailNat m q μ t by exact_mod_cast h)

end Lemmata.MaximumRatioAugmentation.Arithmetic
