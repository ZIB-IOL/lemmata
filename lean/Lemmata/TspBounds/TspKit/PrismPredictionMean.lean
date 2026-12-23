module

public import Lemmata.TspBounds.TspKit.PrismPredictionPair
public import Lemmata.TspBounds.TspKit.PrismWalshSignal

@[expose] public section

namespace Lemmata.TspBounds

/-! The prediction bound holds conditionally at every possible label.
The unbiased central ratio has no dependence on that label. -/
noncomputable section
namespace Prism.Strata
open Tensor Finset
open Tensor.Pack.Quad (s)
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000

lemma X_range (v : Label) : X v ∈ Set.Icc (0:ℝ) 1 := Warp.X_range (price_ok v)
lemma cap_bounds (v : Label) : cap v ∈ Set.Icc (0:ℝ) 0.064 := by
  obtain ⟨hl,hu⟩ := X_range v
  have he := (pow_le_pow_left₀ hl hu 2).trans_eq (one_pow _)
  have ht := sub_nonneg.mpr he
  unfold cap
  constructor
  · positivity
  have hh : X v^4 ≤ X v^2 := by nlinarith only [mul_nonneg (sq_nonneg (X v)) ht]
  have hw := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 + 0.128*(1-X v^2))
  linarith only [hw,ht,sq_nonneg (1-X v^2)]
lemma cap_zero {v : Label} (hv : v.x = 0) : cap v = 0 := by
  simp [cap,X,Warp.X,TspKit.LogChord.inside,price,hv,Saddle.y]

def pin {L : Type} (w : L → Label) (v : Label) (i : Fin 6) (a : Core L) :=
  Function.update (w ∘ a) i v

namespace Prediction
def estimate (i : Fin 6) (u : Core Label) (v : Rim Label) (d : Signs) :=
  z i (freq u) (Joint.newBias s v) d
def effect (i : Fin 6) (u : Core Label) (v : Rim Label) (d : Signs) :=
  diff i (freq u) (Joint.newBias s v) d

variable {L : Type} (w : L → Label)

lemma at_pin (v i a) :
    freq (pin w v i a) = Function.update (Walsh.prices w a) i (price v) := by
  funext j
  by_cases h : j = i
  · subst j;simp [freq,pin,price]
  simp [freq,pin,Walsh.prices,h]

lemma unchanged (v i a b d) :
    Walsh.R i (freq (pin w v i a)) (Walsh.shifts w b) d = Walsh.response w i a b d := by
  unfold Walsh.response Walsh.shifts
  rw [Walsh.R_eq (freq_ok _) (Joint.new_ok _ _),Walsh.R_eq (y := Walsh.prices w a) (freq_ok _) (Joint.new_ok _ _),at_pin]
  simp only [Function.update_idem]

lemma at_label (v i a b d) :
    X v ^ 4 * (Walsh.response w i a b d ^ 2 +
      2*(1-X v ^ 2)*Walsh.response w i a b d ^ 4) ≤
      effect i (pin w v i a) (w ∘ b) d ^ 2 := by
  have hh := diff_lower (freq_ok (pin w v i a)) (Joint.new_ok s (w ∘ b)) i d
  rw [show freq (pin w v i a) i = price v by rw [at_pin,Function.update_self],
    ← show Walsh.shifts w b = Joint.newBias s (w ∘ b) from rfl,unchanged] at hh
  exact hh

variable [Fintype L] [Nonempty L]

def H (v : Label) := 0.8*(𝔼 i, 𝔼 a, 𝔼 b : Rim L, 𝔼 d,
  effect i (pin w v i a) (w ∘ b) d ^ 2)

omit [Nonempty L] in
lemma H_nn (v : Label) : 0 ≤ H w v := by
  refine mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)

theorem conditional (h : Range w) (v : Label) : cap v ≤ H w v :=
  (Walsh.cap_mean w h v).trans (mul_le_mul_of_nonneg_left
    (expect_le_expect fun i _ => expect_le_expect fun a _ => expect_le_expect fun b _ =>
      expect_le_expect fun d _ => at_label w v i a b d) (by norm_num))

end Prediction
end Prism.Strata
