module

public import Lemmata.PerfectComm.Iterated.Stage

/-! One round of updates in a lifted reduction. Records may overlap,
even in a single stage. The factor in the sparsity threshold pays for
every occurrence. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V U E : Finset α} {l r : Logbook α} {a t e u n B : ℕ} {W : ℝ}

lemma step_decay (nn : NN w) (pu : 0 < u) (uv : U ⊆ V)
    (em : Weighted.mass w E ≤ Weighted.mass w V / 2^(4*u))
    (hit : ∀ x ∈ U, x ∉ E → 1 ≤ freq r x) :
    Weighted.mass (damp w (4*u) r) U ≤ Weighted.mass w V / 2^(3*u) := by
  have first := (damp_total nn (4*u) r E).trans em
  have rest : Weighted.mass (damp w (4*u) r) (U \ E) ≤ Weighted.mass w V / 2^(4*u) := by
    apply le_trans (b:=Weighted.mass w (U \ E) / 2^(4*u)) _
      (div_le_div_of_nonneg_right (nn.mono (sdiff_subset.trans uv)) (by positivity))
    unfold Weighted.mass
    rw [sum_div]
    apply sum_le_sum
    intro x hx
    obtain ⟨xu,xe⟩ := mem_sdiff.mp hx
    exact div_le_div_of_nonneg_left (nn x) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (hit _ xu xe)))
  apply ((damp_nn nn (4*u) r).diff U E).trans
  apply (add_le_add rest first).trans
  rw [← two_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (nn.pos V)
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma step_original (nn : NN w) (le : Weighted.mass (damp w a l) V ≤ W)
    (size : t + a*l.length ≤ e)
    (logs : Logged G (damp w a l) (Weighted.mass (damp w a l) V / 2^e) r) :
    Logged G w (W / 2^t) r := by
  intro f X hx x xx
  let D := nbr (color G f) X x
  have low : Weighted.mass w D / 2^(a*l.length) ≤ Weighted.mass (damp w a l) D :=
    damp_mass nn (fun y _ => Nat.mul_le_mul_left _ (freq_len l y))
  have h := (low.trans (logs f X hx x xx)).trans
    (div_le_div_of_nonneg_right le (by positivity))
  have pw := ((damp_nn nn a l).pos V).trans le
  have s := h.trans (div_le_div_of_nonneg_left pw (by positivity)
    (pow_le_pow_right₀ (by norm_num) size))
  rw [pow_add,← div_div] at s
  exact (div_le_div_iff_of_pos_right (by positivity)).mp s

end Lemmata.PerfectComm.Iterated
