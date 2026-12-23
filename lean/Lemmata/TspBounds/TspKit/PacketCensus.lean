module

public import Lemmata.TspBounds.Common.Census

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Consider P assignment slots per packet, L n packets and 3 n names.
Confinement of all slots of a packets to b names costs a factor
(a/n)^r where a+b+r = P a. Positive linear r handles independence.
The boundary case r = 0 suffices to bound the number of short cycles. -/
noncomputable section
namespace TspKit.Packet
open Finset TspCount FixedHost.Rank
variable {P L n a b r : ℕ}

def growth (P L : ℕ) := 4*L*12^P*P^P
def multiplier (P L : ℕ) := (16*growth P L)^2

lemma count_nat (hp : 0 < P) (hs : a+b+r = P*a) :
    (L*n).choose a * (3*n).choose b * b^(P*a) ≤
      growth P L ^ a * a^r * n^(a+b) := by
  have ha : 0 < a^a := by cases a <;> simp
  refine Nat.le_of_mul_le_mul_right ?_ ha
  have he : b^(P*a) = b^b*b^(a+r) := by rw [← pow_add]; congr 1; omega
  calc
    _ = ((L*n).choose a * a^a) * ((3*n).choose b * b^b) * b^(a+r) := by rw [he]; ring
    _ ≤ (4*(L*n))^a * (4*(3*n))^b * (P*a)^(a+r) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Draw.choose_bound _ _) (Draw.choose_bound _ _))
        (Nat.pow_le_pow_left (by omega) _)
    _ = (4*L)^a * 12^b * P^(a+r) * (a^a*a^r*n^(a+b)) := by
      rw [show 4*(3*n)=12*n by ring]
      simp only [mul_pow,pow_add]
      ring
    _ ≤ (4*L)^a * 12^(P*a) * P^(P*a) * (a^a*a^r*n^(a+b)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right hp (by omega)))
    _ = growth P L ^ a * a^r * n^(a+b) * a^a := by
      rw [growth,pow_mul 12,pow_mul P]
      simp only [mul_pow]
      ring

lemma risk_nat (hp : 0 < P) (hl : 0 < L) (hs : a+b+r = P*a)
    (hr : a ≤ 2*r) (hn : multiplier P L*a ≤ n) :
    16^a * ((L*n).choose a * (3*n).choose b * b^(P*a)) ≤ n^(P*a) := by
  have hg : 0 < 16*growth P L := by unfold growth; positivity
  calc
    _ ≤ 16^a * (growth P L ^ a * a^r * n^(a+b)) :=
      Nat.mul_le_mul_left _ (count_nat hp hs)
    _ = (16*growth P L)^a * a^r * n^(a+b) := by rw [mul_pow]; ring
    _ ≤ (16*growth P L)^(2*r) * a^r * n^(a+b) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg hr))
    _ = (multiplier P L*a)^r * n^(a+b) := by rw [pow_mul,mul_pow (multiplier P L),multiplier]
    _ ≤ n^r * n^(a+b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = n^(P*a) := by rw [← pow_add]; congr 1; omega

lemma census (hp : 0 < P) (hl : 0 < L) (hn : 0 < n) (hs : a+b+r = P*a)
    (hr : a ≤ 2*r) (hd : multiplier P L*a ≤ n) :
    ((L*n).choose a:ℝ) * ((3*n).choose b * ((b:ℝ)/n)^(P*a)) ≤ (1/16:ℝ)^a := by
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,← mul_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (16^a)]
  exact_mod_cast risk_nat hp hl hs hr hd

lemma dense_count (hp : 0 < P) (hn : 0 < n) (hs : a+b = P*a) (L : ℕ) :
    ((L*n).choose a:ℝ) * ((3*n).choose b * ((b:ℝ)/n)^(P*a)) ≤ growth P L ^ a := by
  have h := count_nat (L := L) (n := n) hp (r := 0) hs
  rw [pow_zero,mul_one,hs] at h
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast h

end TspKit.Packet
