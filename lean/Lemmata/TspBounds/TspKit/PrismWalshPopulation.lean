module

public import Lemmata.TspBounds.TspKit.PrismWalshTestVector
public import Lemmata.TspBounds.TspKit.PrismWalshMoment
public import Lemmata.TspBounds.TspKit.PrismStrataCases

@[expose] public section

namespace Lemmata.TspBounds

/-! Average over independent uniform list names at all nine positions.
Each role contributes its own second moment, even when two list names
happen to coincide. -/
noncomputable section
namespace Prism.Strata.Walsh
open Tensor Finset TspCount
open Tensor.Pack.Quad (s)
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type} [Fintype L] [Nonempty L] (w : L → Label)

def prices (a : Core L) := freq (w ∘ a)
def shifts (b : Rim L) := Joint.newBias s (w ∘ b)
def insideMean := 𝔼 k, tau (w k)
def outsideMean (j : Bool) := 𝔼 k, nu j (w k)

lemma squared (v : Label) : U (price v)^2 = tau v := U_sq _
lemma tau_le (v : Label) : tau v ≤ 1 := by
  rw [← squared,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (U_abs (price_ok v)) 2).trans_eq (one_pow _)
lemma inside_le : insideMean w ≤ 1 :=
  (expect_le_expect (s := univ) (fun k _ => tau_le (w k))).trans_eq (Fintype.expect_const _)
lemma inside_ok (h : Range w) : insideMean w ∈ Set.Icc (0.405:ℝ) 1 :=
  ⟨h.inside,inside_le w⟩
omit [Nonempty L] in
lemma outside_ok (h : Range w) (j) : outsideMean w j ∈ Set.Icc (0.29:ℝ) 0.46 :=
  h.outside j
lemma mean_energy (i f) :
    (𝔼 a : Core L, 𝔼 b : Rim L, energy i (prices w a) (shifts w b) f) =
      value (insideMean w) (outsideMean w false) (outsideMean w true) i f := by
  let g (j : Fin 6) (k : L) := pick ((if i = j then 1 else U (price (w k)))^2) (f (.inl j))
  let t (j : Weave.Color) (k : L) := pick (nu (Joint.which j) (w k)) (f (.inr j))
  have he (a : Core L) (b : Rim L) :
      energy i (prices w a) (shifts w b) f = (∏ j, g j (a j))*(∏ j, t j (b j)) := by
    rw [energy,Fintype.prod_sum_type]
    rfl
  simp only [he,← mul_expect,← expect_mul,mean_prod g,mean_prod t,value]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    by_cases hj : i = j <;> cases hf : f (.inl j) <;>
      simp [g,pick,hj,hf,squared,insideMean]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = 2 <;> cases hf : f (.inr j) <;>
    simp only [t,hf] <;> simp [pick,Joint.which,hj,outsideMean]

def valP := P (insideMean w) (outsideMean w false) (outsideMean w true)
def valQ := Q (insideMean w) (outsideMean w false) (outsideMean w true)
lemma valP_pos (h : Range w) : 0 < valP w := by
  have ha := (inside_ok w h).1
  have hb := (outside_ok w h false).1
  have hc := (outside_ok w h true).1
  have hv (i f) : 0 < value (insideMean w) (outsideMean w false) (outsideMean w true) i f := by
    unfold value pick
    apply mul_pos <;> refine prod_pos fun j _ => ?_ <;> split_ifs <;> linarith only [ha,hb,hc]
  rw [valP,P,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact div_pos (sum_pos (fun i _ => sum_pos (fun j _ => mul_pos (low_pos _ _) (hv _ _))
    univ_nonempty) univ_nonempty) (by norm_num)
lemma moments (h : Range w) : 0.064 * valQ w ≤ 0.8 * valP w ^ 2 :=
  moment (inside_ok w h) (outside_ok w h _) (outside_ok w h _)



def response (i : Fin 6) (a : Core L) (b : Rim L) (d : Signs) := R i (prices w a) (shifts w b) d
def predictor (i : Fin 6) (a : Core L) (b : Rim L) (d : Signs) :=
  vector i (prices w a) (shifts w b) d

lemma first_mean : valP w ≤ 𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, response w i a b d * predictor w i a b d := by
  refine le_trans (le_of_eq ?_) (expect_le_expect (s := univ) (fun i _ =>
    expect_le_expect (s := univ) (fun a _ => expect_le_expect (s := univ) (fun b _ =>
      first_estimate (y := prices w a) (B := shifts w b) (freq_ok _) (Joint.new_ok _ _) i))))
  simp only [expect_sum_comm,← mul_expect,mean_energy,valP,P]

lemma second_mean : (𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, predictor w i a b d ^ 2) ≤ valQ w := by
  refine (expect_le_expect (s := univ) (fun i _ =>
    expect_le_expect (s := univ) (fun a _ => expect_le_expect (s := univ) (fun b _ =>
      second_estimate (y := prices w a) (B := shifts w b) (freq_ok _) (Joint.new_ok _ _) i)))).trans_eq ?_
  simp only [expect_sum_comm,expect_add_distrib,← mul_expect,mean_energy,valQ,Q]

end Prism.Strata.Walsh
