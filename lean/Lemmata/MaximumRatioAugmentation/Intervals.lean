module

public import Lemmata.MaximumRatioAugmentation.PrimeCode

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset Lemmata.MaximumRatioAugmentation.Walsh

/-- In a balanced signed block a partial sum is bounded by both its length and
its complement's length. This proves the half-block estimate. -/
lemma partial_balanced {B r : ℕ} (f : ℕ → ℤ) (hr : r≤B) (hf : ∀ l, |f l|≤1)
    (hz : ∑ l ∈ range B, f l = 0) : 2*|∑ l ∈ range r, f l|≤B := by
  have bound (g : ℕ → ℤ) (h : ∀ l, |g l|≤1) (k : ℕ) : |∑ l ∈ range k, g l|≤k := by
    calc |∑ l ∈ range k, g l| ≤ ∑ l ∈ range k, |g l| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _l ∈ range k, (1:ℤ) := sum_le_sum (fun i _ => h i)
         _ = _ := by simp
  have a := bound f hf r
  have b := bound (fun l => f (r+l)) (fun l => hf (r+l)) (B-r)
  have he := sum_range_add f r (B-r)
  rw [Nat.add_sub_of_le hr,hz] at he
  have he' : (∑ l ∈ range (B-r), f (r+l)) = -(∑ l ∈ range r, f l) := by omega
  rw [he',abs_neg,Nat.cast_sub hr] at b
  omega

/-- The contribution from the complete blocks of the prefix. -/
def full (p d i j k : ℕ) : ℤ :=
  ∑ u ∈ range k, if affine p i u=affine p j u then (2:ℤ)^d else 0

/-- Prefix character sum in block coordinates (all full blocks and a remainder). -/
noncomputable def prefixSum (p d i j k : ℕ) : ℤ :=
  full p d i j (k/2^d) + ∑ l ∈ range (k%2^d), term d (affine p i (k/2^d)) (affine p j (k/2^d)) l

lemma prefix_bounds {p d i j k : ℕ} (hp : p.Prime) (hpd : p≤2^d)
    (hi : i<p^2) (hj : j<p^2) (hne : i≠j) (hk : k≤p*2^d) :
    -(2:ℤ)^d ≤ 2*prefixSum p d i j k ∧ 2*prefixSum p d i j k ≤ 3*(2:ℤ)^d := by
  classical
  let B := 2^d
  let u := k/B
  let r := k%B
  have hB : 0<B := pow_pos (by decide) _
  have hu : u≤p := Nat.le_trans (Nat.div_le_div_right hk) (by simp [B])
  have hr : r<B := Nat.mod_lt _ hB
  let coll (v : ℕ) := affine p i v=affine p j v
  have unique {a b : ℕ} (ha : a<p) (hb : b<p) (h1 : coll a) (h2 : coll b) :=
    affine_collision_unique hp hi hj hne ha hb h1 h2
  have hfull : full p d i j u = if ∃ v<u, coll v then (B:ℤ) else 0 := by
    split_ifs with h
    · obtain ⟨v,hv,he⟩ := h
      unfold full
      rw [sum_eq_single v]
      · simpa [he,coll,B] using (show (if coll v then (2:ℤ)^d else 0)=(B:ℤ) by simp [he,B])
      · intro w hw hne'
        have nw : ¬ coll w := fun hh => hne' (unique ((mem_range.mp hw).trans_le hu) (hv.trans_le hu) hh he)
        simp [coll] at nw; simp [nw]
      · simp [hv]
    · apply sum_eq_zero
      intro w hw
      have nw : ¬coll w := fun hh => h ⟨w,mem_range.mp hw,hh⟩
      simp [coll] at nw; simp [nw]
  change -(2:ℤ)^d ≤ 2*(full p d i j u+∑ l ∈ range r, term d (affine p i u) (affine p j u) l) ∧ _
  change _ ∧ 2*(full p d i j u+∑ l ∈ range r, term d (affine p i u) (affine p j u) l) ≤ 3*(2:ℤ)^d
  rw [hfull]
  have hcast : (B:ℤ) = (2:ℤ)^d := by simp [B]
  have hnon : 0 ≤ (2:ℤ)^d := by positivity
  by_cases he : coll u
  · have one (l : ℕ) : term d (affine p i u) (affine p j u) l=1 := by
      change affine p i u = affine p j u at he
      simp [term,he,character,zero,signBit]
    simp only [one,sum_const,card_range,nsmul_eq_mul,mul_one]
    by_cases hup : u<p
    · have hnot : ¬∃ v<u, coll v := by rintro ⟨v,hv,hv'⟩; exact hv.ne (unique (hv.trans hup) hup hv' he)
      simp only [hnot,ite_false,zero_add]; rw [← hcast]; omega
    · have hu' : u=p := by omega
      have hkr := Nat.div_add_mod k B
      change B*u+r=k at hkr
      rw [hu',Nat.mul_comm B p] at hkr
      have hr0 : r=0 := by change k≤p*B at hk; omega
      rw [hr0,hcast]; split_ifs <;> omega
  · have hpart := partial_balanced (B:=B) (term d (affine p i u) (affine p j u)) hr.le
        (fun l => (term_abs ..).le) (balanced_block ((Nat.mod_lt _ hp.pos).trans_le hpd)
          ((Nat.mod_lt _ hp.pos).trans_le hpd) he)
    have hp1 := le_abs_self (∑ l ∈ range r, term d (affine p i u) (affine p j u) l)
    have hp2 := neg_abs_le (∑ l ∈ range r, term d (affine p i u) (affine p j u) l)
    split_ifs <;> rw [← hcast] <;> omega

noncomputable def signAt (p d i j l : ℕ) : ℤ :=
  term d (affine p i (l/2^d)) (affine p j (l/2^d)) (l%2^d)

/-- Identify the block formula with the actual signed prefix, including partial end blocks. -/
theorem sum_signAt {p d : ℕ} (hp : 0<p) (hpd : p≤2^d) (i j k : ℕ) :
    ∑ l ∈ range k, signAt p d i j l = prefixSum p d i j k := by
  let B := 2^d
  have hB : 0<B := pow_pos (by decide) _
  have splitBlock (u r : ℕ) (hr : r≤B) : (∑ l ∈ range r, signAt p d i j (B*u+l)) =
      ∑ l ∈ range r, term d (affine p i u) (affine p j u) l := by
    apply sum_congr rfl; intro l hl
    have hl' : l<B := (mem_range.mp hl).trans_le hr
    change term d (affine p i ((B*u+l)/B)) (affine p j ((B*u+l)/B)) ((B*u+l)%B) = _
    simp [Nat.mul_add_div hB,Nat.div_eq_of_lt hl',Nat.mod_eq_of_lt hl']
  have whole (u : ℕ) : (∑ l ∈ range (B*u), signAt p d i j l) = full p d i j u := by
    induction u with
    | zero => simp [full]
    | succ u ih =>
      rw [Nat.mul_succ,sum_range_add,ih,splitBlock _ _ le_rfl]
      unfold full; rw [sum_range_succ]
      by_cases eq : affine p i u=affine p j u
      · simp [eq,term,character,zero,signBit,B]
      · have hb := balanced_block (a:=affine p i u) (b:=affine p j u) ((Nat.mod_lt _ hp).trans_le hpd) ((Nat.mod_lt _ hp).trans_le hpd) eq
        simp [B,hb,eq]
  conv_lhs => rw [← Nat.div_add_mod k B, sum_range_add, whole, splitBlock _ _ (Nat.mod_lt _ hB).le]
  rfl

/-- Paper's interval bound, with numeric low bits in their printed order. -/
theorem interval_bound {m i j l r : ℕ} (hi : i<width m) (hj : j<width m) (hne : i≠j)
    (hl : l≤width m) (hr : r≤width m) :
    |prefixSum (prime m) (digits m) i j r - prefixSum (prime m) (digits m) i j l| ≤ 2^(digits m+1) := by
  obtain ⟨hp,hw⟩ := prime_spec m
  have hpd : prime m ≤ 2^(digits m) := Nat.le_pow_clog (by decide) _
  have bound : width m ≤ prime m * 2^(digits m) := by nlinarith [Nat.mul_le_mul_left (prime m) hpd]
  have h1 := prefix_bounds hp hpd (hi.trans hw) (hj.trans hw) hne (hl.trans bound)
  have h2 := prefix_bounds hp hpd (hi.trans hw) (hj.trans hw) hne (hr.trans bound)
  rw [pow_succ,abs_le]; omega

end Lemmata.MaximumRatioAugmentation.Arithmetic
