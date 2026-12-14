module

public import Lemmata.PerfectComm.Multi.Serve

/-! Two floors lose at most two occurrences per vertex. This is the
only rounding loss charged when the value of a hit doubles. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V X E : Finset α}
  {P : Promise α} {b e a t t' k : ℕ} {p q : ℝ} {l r : Logbook α}

structure Discount (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (b a t e : ℕ) (P : Promise α) : Prop where
  result : ∃ U ⊆ V, ∃ l : Logbook α, Logged G w (Weighted.mass w V / 2^e) l ∧
    (∀ f, slots f l ≤ b) ∧ Inside P U ∧
    Weighted.mass (damp w a l) U ≤ Weighted.mass w V / 2^t

def CanDiscount (G : SimpleGraph α) (b a t e c : ℕ) :=
  ∀ {w : α → ℝ} {V : Finset α} {P : Promise α}, NN w → P ≤ game G → Inside P V →
    Sends P c (Discount G w V b a t e)

lemma exceptional {W : ℝ} (pw : 0 ≤ W) (pk : 8 ≤ k) (bk : b ≤ k) (tk : t ≤ 3*k) :
    (2+48*(b:ℝ))*(W / 2^(8*k)) ≤ W / 2^(2*t) := by
  have up : 2+48*b ≤ (2:ℕ)^(2*k) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 6+k ≤ 2*k))
    rw [pow_add]
    have := Nat.lt_two_pow_self (n:=k)
    norm_num
    omega
  have real : 2+48*(b:ℝ) ≤ 2^(2*k) := by exact_mod_cast up
  apply (mul_le_mul_of_nonneg_right real (by positivity : 0 ≤ W / (2:ℝ)^(8*k))).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^(2*k)),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) pw

lemma rounding (nn : NN w) (time : t'+2*a+1 ≤ 2*t)
    (small : Weighted.mass w E ≤ Weighted.mass w V / 2^(2*t))
    (old : Weighted.mass (damp w a l) X ≤ Weighted.mass w V / 2^(2*t))
    (keep : ∀ x ∈ X, x ∉ E → freq l x ≤ 2*freq r x+2) :
    Weighted.mass (damp w (2*a) r) X ≤ Weighted.mass w V / 2^t' := by
  let W := Weighted.mass w V
  have pw : 0 ≤ W := nn.pos V
  have price : (2:ℝ)^(2*a)*(W / 2^(2*t)) ≤ W / 2^(t'+1) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm ((2:ℝ)^(2*a)),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) pw
  have rest : Weighted.mass (damp w (2*a) r) (X \ E) ≤ W / 2^(t'+1) := by
    have low := ((damp_nn nn a l).mono (sdiff_subset (s:=X) (t:=E))).trans old
    apply le_trans _ ((mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (2:ℝ)^(2*a))).trans price)
    unfold Weighted.mass
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have le : a*freq l x ≤ 2*a+2*a*freq r x := by
      nlinarith only [Nat.mul_le_mul_left a (keep x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)]
    unfold damp
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm ((2:ℝ)^(2*a)),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (nn x)
  have ex : Weighted.mass (damp w (2*a) r) E ≤ W / 2^(t'+1) :=
    ((damp_total nn _ _ _).trans small).trans
      (div_le_div_of_nonneg_left pw (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  apply ((damp_nn nn (2*a) r).diff X E).trans
  apply (add_le_add rest ex).trans_eq
  rw [pow_succ]
  unfold W
  field_simp
  ring

end Lemmata.PerfectComm.Multi
