module

public import Lemmata.PerfectComm.Iterated.Iterate
public import Lemmata.PerfectComm.Iterated.Base

/-! Turn the first weighted reduction into a stage for the initial lists. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {P : Promise α}
  {V : Finset α} {u n b d e c : ℕ}

lemma stage [Fintype α] (free : Clean G) (nn : NN w) (legal : P ≤ game G)
    (inside : Inside P V) (pu : 0 < u) (size : (5+4*width b)*u ≤ e)
    (h : Sends P c
      (Reduced G w V (Weighted.mass w V / 2^((5+4*width b)*u)) b)) :
    Sends P (c + (e*width b + e*width b)) (Step G w V (Weighted.mass w V / 2^(4*u))
      (Weighted.mass w V / 2^e) (2*width b)) := by
  by_cases pos : 0 < Weighted.mass w V
  · let W := Weighted.mass w V
    let g := 1+4*width b
    have pe : 0 < e := lt_of_lt_of_le (by positivity) size
    have pp : 0 < W := pos
    have cap : (1+4*(width b:ℝ))*(W / 2^((5+4*width b)*u)) ≤ W / 2^(4*u) := by
      have factor : 1+4*(width b:ℝ) ≤ 2^(g*u) := by
        exact_mod_cast ((Nat.le_mul_of_pos_right g pu).trans
          (Nat.lt_two_pow_self (n:=g*u)).le)
      apply (mul_le_mul_of_nonneg_right factor (by positivity :
        0 ≤ W / (2:ℝ)^((5+4*width b)*u))).trans_eq
      rw [show (5+4*width b)*u = g*u + 4*u by unfold g; ring,pow_add]
      field_simp
    apply h.bind
    intro Q sub red
    have le : W / 2^e ≤ W / 2^((5+4*width b)*u) :=
      div_le_div_of_nonneg_left pp.le (by positivity) (pow_le_pow_right₀ (by norm_num) size)
    have eq : W ≤ (2:ℝ)^e * (W / 2^e) := by apply le_of_eq; field_simp
    apply (red.finish free nn (sub.trans legal) (by positivity) le pe eq).mono le_rfl
    intro R _ step
    obtain ⟨U,sub,E,l,low,rest⟩ := step.result
    exact ⟨U,sub,E,l,low.trans cap,rest⟩
  · have zero := le_antisymm (le_of_not_gt pos) (nn.pos V)
    exact Sends.now (Step.tiny inside (by simp [zero]))

end Lemmata.PerfectComm.Iterated
