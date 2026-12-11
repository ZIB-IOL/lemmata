module

public import Lemmata.MaximumRatioAugmentation.Intervals

@[expose] public section

/-! Prefix splicing of the printed even/odd pairs. Coordinates are kept as two
bit planes (a fixed permutation of the paper's interleaved pairs). -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset Lemmata.MaximumRatioAugmentation.Walsh

noncomputable def eps (m i j : ℕ) : Bool :=
  code (binary (digits m) (affine (prime m) i (j/2^(digits m)))) (binary (digits m) (j%2^(digits m)))
def pair (odd e : Bool) : Bool×Bool := (odd ^^ e, e)
noncomputable def word (m μ j : ℕ) := pair (decide (μ%2=1)) (eps m (μ/2) j)
noncomputable def splice (m μ r j : ℕ) := if j<r then word m (μ+1) j else word m μ j

def pd (a b : Bool×Bool) : ℤ := delta a.1 b.1+delta a.2 b.2
lemma pair_dist (a b x y : Bool) : pd (pair a x) (pair b y) =
    if a=b then 1-signBit x*signBit y else 1 := by cases a <;> cases b <;> cases x <;> cases y <;> decide

lemma word_dist (m μ ν j : ℕ) : pd (word m μ j) (word m ν j) =
    if μ%2=ν%2 then 1-signAt (prime m) (digits m) (μ/2) (ν/2) j else 1 := by
  unfold word; rw [pair_dist]
  have he : decide (μ%2=1)=decide (ν%2=1) ↔ μ%2=ν%2 := by simp; omega
  by_cases eq : μ%2=ν%2
  · simp [eq,eps,signAt,term,← character_mul]
  · simp [eq,he.not.mpr eq]

/-- Prefix and interval sums used by the exposed splice distance. -/
def pref (f : ℕ → ℤ) (k : ℕ) := ∑ j ∈ range k, f j
def seg (f : ℕ → ℤ) (a b : ℕ) := pref f b - pref f a
private lemma seg_shift (f : ℕ → ℤ) {a b : ℕ} (h : a≤b) :
    seg f a b = ∑ j ∈ range (b-a), f (a+j) := by
  unfold seg pref
  conv_lhs => lhs; rw [← Nat.add_sub_of_le h, sum_range_add]
  omega
private lemma seg_congr {f g : ℕ → ℤ} {a b : ℕ} (h : a≤b) (e : ∀ j, a≤j → j<b → f j=g j) :
    seg f a b=seg g a b := by
  rw [seg_shift f h,seg_shift g h]; apply sum_congr rfl; intro j hj; apply e <;> have := mem_range.mp hj <;> omega
private lemma seg_one {a b : ℕ} : seg (fun _ => 1) a b = (b:ℤ)-a := by simp [seg,pref]
private lemma seg_self (m μ a b : ℕ) : seg (fun j => pd (word m μ j) (word m μ j)) a b = 0 := by simp [seg,pref,pd,delta]

noncomputable def piece (m μ ν a b : ℕ) := seg (fun j => pd (word m μ j) (word m ν j)) a b
private lemma piece_opposite {m μ ν a b : ℕ} (h : μ%2≠ν%2) : piece m μ ν a b = (b:ℤ)-a := by
  simp [piece,word_dist,h,seg,pref]

private lemma piece_lower {m μ ν a b : ℕ} (hμ : μ<ν) (hν : ν<2*width m) (ha:a≤width m) (hb:b≤width m) :
    (b:ℤ)-a-2^(digits m+1) ≤ piece m μ ν a b := by
  by_cases eq : μ%2=ν%2
  · have hne : μ/2≠ν/2 := by omega
    have bound := interval_bound (show μ/2<width m by omega) (show ν/2<width m by omega) hne ha hb
    have hpd : prime m ≤ 2^(digits m) := Nat.le_pow_clog (by decide) _
    simp [piece,word_dist,eq,seg,pref,sum_sub_distrib,sum_signAt (prime_spec m).1.pos hpd]
    linarith [(abs_le.mp bound).2]
  · rw [piece_opposite eq]
    have : 0≤(2:ℤ)^(digits m+1) := by positivity
    omega

noncomputable def ydist (m μ ν r s : ℕ) : ℤ :=
  ∑ j ∈ range (width m), pd (splice m μ r j) (splice m ν s j)

/-- Three contiguous segments suffice; no enumeration of code pairs. -/
private lemma split_dist {m μ ν r s : ℕ} (hr:r≤width m) (hs:s≤width m) :
    ydist m μ ν r s = piece m (μ+1) (ν+1) 0 (min r s) +
      (if r≤s then piece m μ (ν+1) r s else piece m (μ+1) ν s r) + piece m μ ν (max r s) (width m) := by
  let f := fun j => pd (splice m μ r j) (splice m ν s j)
  have part : ydist m μ ν r s = seg f 0 (min r s)+seg f (min r s) (max r s)+seg f (max r s) (width m) := by
    change pref f (width m)=_; simp [seg,pref]
  rw [part]
  have first : seg f 0 (min r s) = piece m (μ+1) (ν+1) 0 (min r s) := by
    apply seg_congr (Nat.zero_le _); intro j _ hj; simp [f,splice,lt_of_lt_of_le hj (min_le_left ..),lt_of_lt_of_le hj (min_le_right ..)]
  have last : seg f (max r s) (width m) = piece m μ ν (max r s) (width m) := by
    apply seg_congr (max_le hr hs); intro j hj _; simp [f,splice,not_lt.mpr ((le_max_left ..).trans hj),not_lt.mpr ((le_max_right ..).trans hj)]
  rw [first,last]
  by_cases hrs : r≤s
  · simp only [hrs,ite_true,min_eq_left hrs,max_eq_right hrs]; congr 2
    apply seg_congr hrs; intro j h1 h2; simp [f,splice,not_lt.mpr h1,h2]
  · have hsr := le_of_not_ge hrs
    simp only [hrs,ite_false,min_eq_right hsr,max_eq_left hsr]; congr 2
    apply seg_congr hsr; intro j h1 h2; simp [f,splice,not_lt.mpr h1,h2]

lemma ydist_same {m μ r s} (hrs:r≤s) (hs:s≤width m) : ydist m μ μ r s=(s:ℤ)-r := by
  rw [split_dist (hrs.trans hs) hs]; simp [hrs,piece,seg_self]
  exact piece_opposite (by omega : μ%2≠(μ+1)%2)

lemma ydist_adjacent {m μ r s} (hsr:s≤r) (hr:r≤width m) :
    ydist m μ (μ+1) r s=(width m:ℤ)-((r:ℤ)-s) := by
  rw [split_dist hr (hsr.trans hr),piece_opposite (by omega : (μ+1)%2≠(μ+1+1)%2),piece_opposite (by omega : μ%2≠(μ+1)%2)]
  rw [min_eq_right hsr,max_eq_left hsr]
  split_ifs with h
  · have eq := Nat.le_antisymm h hsr; subst r; simp [piece,seg]
  · simp [piece,seg_self]; ring

lemma ydist_far {m μ ν r s} (hμ:μ<ν) (hν:ν+1<2*width m) (hr:r≤width m) (hs:s≤width m)
    (hfar : μ+1<ν ∨ r<s) : (width m:ℤ)-2^(digits m+2) ≤ ydist m μ ν r s := by
  rw [split_dist hr hs]
  have a := piece_lower (a:=0) (b:=min r s) (show μ+1<ν+1 by omega) hν (Nat.zero_le _) ((min_le_left ..).trans hr)
  have c := piece_lower hμ (by omega : ν<2*width m) (max_le hr hs) (le_refl (width m))
  have p : 0≤(2:ℤ)^(digits m+1) := by positivity
  rw [show digits m+2=(digits m+1)+1 by omega,pow_succ]
  by_cases hrs : r≤s
  · simp only [min_eq_left hrs,max_eq_right hrs,Nat.cast_zero,sub_zero] at *; rw [ite_eq_left hrs]
    by_cases par : μ%2=ν%2
    · rw [piece_opposite (by omega : μ%2≠(ν+1)%2)]; linarith
    · rw [piece_opposite (by omega : (μ+1)%2≠(ν+1)%2),piece_opposite par]
      have := piece_lower (by omega : μ<ν+1) hν hr hs; push_cast; linarith
  · have hsr := le_of_not_ge hrs
    simp only [min_eq_right hsr,max_eq_left hsr,Nat.cast_zero,sub_zero] at *; rw [ite_eq_right hrs]
    by_cases par : μ%2=ν%2
    · rw [piece_opposite (by omega : (μ+1)%2≠ν%2)]; linarith
    · rw [piece_opposite (by omega : (μ+1)%2≠(ν+1)%2),piece_opposite par]
      have := piece_lower (by omega : μ+1<ν) (by omega : ν<2*width m) hs hr; push_cast; linarith

end Lemmata.MaximumRatioAugmentation.Arithmetic
