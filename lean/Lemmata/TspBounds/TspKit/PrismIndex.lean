module

public import Lemmata.TspBounds.TspKit.PrismFast
public import Lemmata.TspBounds.TspKit.Radix

@[expose] public section

namespace Lemmata.TspBounds

/-! A packed column for all 32 signs. Only natural-number operations
are needed after rounding the seven local prices. -/
namespace Prism.Tensor
open TspKit Finset
open scoped BigOperators
open Typical (Bits)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def address (d : Signs) :=
  16*(d 0).toNat+8*(d 1).toNat+4*(d 2).toNat+2*(d 3).toNat+(d 4).toNat

lemma address_injective : Function.Injective address := by
  intro d e h
  have hd (i) : (d i).toNat ≤ 1 := by cases d i <;> decide
  have he (i) : (e i).toNat ≤ 1 := by cases e i <;> decide
  have hh (u v : Bool) (hc : u.toNat = v.toNat) : u = v := by
    cases u <;> cases v <;> first | rfl | contradiction
  unfold address at h
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3; have h4 := hd 4
  have k0 := he 0; have k1 := he 1; have k2 := he 2; have k3 := he 3; have k4 := he 4
  funext i;fin_cases i <;> apply hh <;> norm_num <;> omega

abbrev Six := Bool × Bool × Bool × Bool × Bool × Bool
def give (u : Six) : Word :=
  ![u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,u.2.2.2.2.2]
def six : Six ≃ Word where
  toFun := give
  invFun x := (x 0,x 1,x 2,x 3,x 4,x 5)
  left_inv _ := rfl
  right_inv x := by funext i;fin_cases i <;> rfl

def both (f : Bool → ℕ) := f true + f false
def sum6 (f : Word → ℕ) :=
  both fun i => both fun j => both fun k => both fun l => both fun g => both fun h =>
    f ![i,j,k,l,g,h]

lemma sum6_eq (f : Word → ℕ) : sum6 f = ∑ w, f w := by
  rw [← Equiv.sum_comp six f]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

def radix : ℕ := 2^256
def packed (q : Word) (p : Mask) :=
  sum6 fun j => bestNat q j p * radix^address (tag q j p)

lemma step_le : ∀ q j x b, step q j x b ≤ base10 := by decide +kernel
lemma win_le (q j : Word) (p) : win q j p ≤ units := by
  refine sup'_le _ _ (fun c _ => ?_)
  unfold take
  split
  · have he := prod_le_prod (s := univ) (fun i _ =>
      show pointRate q j p (build q p c) i ≤ base10 from step_le _ _ _ _)
    rw [prod_const,card_univ,Fintype.card_fin] at he
    exact he
  exact Nat.zero_le _

lemma small (q : Word) (p) : (∑ j, win q j p) < radix := by
  refine (sum_le_sum (s := univ) (fun j _ => win_le q j p)).trans_lt ?_
  rw [sum_const,card_univ,show Fintype.card Word = 64 by simp [Word,Signals,Core],smul_eq_mul]
  decide +kernel

theorem packed_eq (q : Word) (p : Mask) (d : Signs) :
    Radix.digit radix (address d) (packed q p) = integer q d p := by
  have he : packed q p = Radix.collect radix (fun j => address (tag q j p)) (fun j => win q j p) := by
    simp only [packed,sum6_eq,bestNat_eq,Radix.collect]
  rw [he,Radix.unpack (by decide : 0 < radix) _ _ _ (small _ _)]
  simp only [integer,value,address_injective.eq_iff]

end Prism.Tensor
