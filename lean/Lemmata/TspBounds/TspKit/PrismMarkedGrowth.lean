module

public import Lemmata.TspBounds.TspKit.PrismMarkedPrice
public import Lemmata.TspBounds.TspKit.PrismDecay

@[expose] public section

namespace Lemmata.TspBounds

/-! A common polynomial bound for all per-list costs. Its degree
depends only on the fixed rounding grid. No power set needs to be
enumerated. The list length is chosen before the asymptotic in n. -/
noncomputable section
namespace Prism.Strata.Decay
open TspKit Finset TspCount Real Filter
open scoped BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ} {c : ℝ}

def rate (l : ℕ) (c : ℝ) :=
  64*((Fintype.card (Kind l):ℝ)*c)^3*exp (-RowTest.save)^(4*l)

structure Fits (G : Type) [Fintype G] [DecidableEq G] (l : ℕ) (c : ℝ) : Prop where
  one : 1 ≤ c
  alphabet : (Fintype.card (G → Bool):ℝ) ≤ c
  route : Histogram.extra (Fin (5*l)) Bool Bool G ≤ c
  count : overheadMarked l ≤ c

def degree (G : Type) [Fintype G] := 12 + (Fintype.card G + Fintype.card G)
def base (l : ℕ) := 10*(l:ℝ)+1

lemma base_two (hl : 0 < l) : 2 ≤ base l := by
  unfold base
  linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]

lemma fits (G : Type) [Fintype G] [DecidableEq G] (hl : 0 < l) : Fits G l (base l ^ degree G) := by
  have ha := base_two hl
  have hb : 1 ≤ base l := one_le_two.trans ha
  have hc : 4*(l:ℝ)+1 ≤ base l := by unfold base;linarith
  have hg : (Fintype.card (G → Bool):ℝ) = 2^Fintype.card G := by
    rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  have hr : Histogram.extra (Fin (5*l)) Bool Bool G = base l^(Fintype.card G+Fintype.card G) := by
    rw [Histogram.extra,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,pow_add,base]
    rw [show 5*(l:ℝ)*2 = 10*l by ring]
  have hu : overheadMarked l ≤ base l ^ 12 := by
    rw [overheadMarked,Short.extra,overhead]
    push_cast
    rw [show 2*(5*(l:ℝ))=10*l by ring]
    calc
      _ ≤ base l^4*(base l^4*base l^4) := by unfold base;gcongr;norm_num
      _ = _ := by ring
  refine ⟨one_le_pow₀ hb,?_,?_,?_⟩
  · rw [hg]
    exact (pow_le_pow_left₀ (by norm_num) ha _).trans
      (pow_le_pow_right₀ hb ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  · rw [hr]
    exact pow_le_pow_right₀ hb (Nat.le_add_left _ _)
  exact hu.trans (pow_le_pow_right₀ hb (Nat.le_add_right _ _))

lemma small_rate (d : ℕ) : ∀ᶠ l : ℕ in atTop, rate l (base l ^ d) ≤ 1/128 := by
  have hs : 1 < exp RowTest.save ^ 4 :=
    one_lt_pow₀ (one_lt_exp_iff.mpr RowTest.save_pos) (by decide)
  filter_upwards [absorb_poly 10 (by norm_num) (13+(5+d)*3) hs,eventually_gt_atTop (0:ℕ)]
    with l h hl
  have ha := base_two hl
  have hb : 4*(l:ℝ)+1 ≤ base l := by unfold base;linarith
  have hp : 0 < base l := lt_of_lt_of_le (by norm_num) ha
  have ht : 64*128 ≤ base l^13 := (pow_le_pow_left₀ (by norm_num) ha 13).trans'
    (by norm_num : (64:ℝ)*128 ≤ 2^13)
  have hc : (Fintype.card (Kind l):ℝ)*base l^d ≤ base l^(5+d) := by
    rw [kind_card,pow_add]
    push_cast
    rw [show 2*(5*(l:ℝ))=10*l by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ base l*base l^4 := by unfold base;gcongr;norm_num
      _ = _ := by ring
  have he := mul_le_mul ht (pow_le_pow_left₀ (by positivity) hc 3) (by positivity) (by positivity)
  rw [← pow_mul,← pow_add] at he
  have hu := he.trans h
  rw [rate,exp_neg,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),pow_mul]
  linarith only [hu]

theorem choose (G : Type) [Fintype G] [DecidableEq G] : ∃ l : ℕ, 0 < l ∧ ∃ c, Fits G l c ∧ rate l c ≤ 1/128 := by
  obtain ⟨l,hl,hr⟩ := ((eventually_gt_atTop (0:ℕ)).and (small_rate (degree G))).exists
  exact ⟨l,hl,_,fits G hl,hr⟩

lemma inflation (l : ℕ) (V : Type) [Fintype V] :
    ∀ᶠ n : ℕ in atTop, Test.inflation V l n ≤ 2^n := by
  let d := Fintype.card V
  filter_upwards [absorb_poly (24*l) (by positivity) (d+d) (by norm_num : (1:ℝ)<2)]
    with n h
  refine le_trans ?_ h
  rw [pow_add,Test.inflation,Histogram.extra]
  unfold d
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  gcongr (?_ + 1)^_ * (?_ + 1)^_ <;> nlinarith [show 0 ≤ (l:ℝ)*n by positivity]

end Prism.Strata.Decay
