module

public import Lemmata.PerfectComm.Iterated.Charge

/-! Repeat a stage and combine the resulting public lists. The final
exponent in the sparsity budget is chosen before the first stage. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {P : Promise α}
  {V : Finset α} {u n h e c j : ℕ}

def Stages (G : SimpleGraph α) (u h e c : ℕ) : Prop :=
  ∀ {w : α → ℝ} {V : Finset α} {P : Promise α}, NN w → P ≤ game G → Inside P V →
  Sends P c (Step G w V (Weighted.mass w V / 2^(4*u)) (Weighted.mass w V / 2^e) h)

structure Trail (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (u h t j : ℕ) (P : Promise α) : Prop where
  result : ∃ U ⊆ V, ∃ l : Logbook α, Logged G w (Weighted.mass w V / 2^t) l ∧
    l.length ≤ h*j ∧ Inside P U ∧
    Weighted.mass (damp w (4*u) l) U ≤ Weighted.mass w V / 2^(3*u*j)

lemma many {t : ℕ} (stages : Stages G u h e c) (pu : 0 < u)
    (nn : NN w) (legal : P ≤ game G) (inside : Inside P V)
    (size : t + (4*u)*(h*j) ≤ e) :
    Sends P (j*c) (Trail G w V u h t j) := by
  induction j with
  | zero =>
    apply Sends.now
    exact ⟨V,le_rfl,[],by simp [Logged],by simp,inside,by simp⟩
  | succ j ih =>
    have smaller : t + 4*u*(h*j) ≤ e :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.le_succ j))) _) size
    rw [Nat.succ_mul]
    apply (ih smaller).bind
    intro Q sub tr
    obtain ⟨U,uv,l,ok,len,live,low⟩ := tr.result
    have nl := damp_nn nn (4*u) l
    apply (stages nl (sub.trans legal) live).mono le_rfl
    intro R sub' step
    obtain ⟨X,xu,E,r,em,logs,lr,inX,hit⟩ := step.result
    have budget := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (4*u) len) t) smaller
    have le := (damp_total nn (4*u) l U).trans (nn.mono uv)
    have sparse := step_original nn le budget logs
    refine ⟨X,xu.trans uv,r ++ l,?_,?_,inX,?_⟩
    · intro f S hs
      exact (List.mem_append.mp hs).elim (sparse _ _) (ok _ _)
    · rw [List.length_append,Nat.mul_succ]; omega
    · rw [damp_append]
      apply (step_decay nl pu xu em hit).trans
      rw [Nat.mul_succ,pow_add,← div_div]
      exact div_le_div_of_nonneg_right low (by positivity)

end Lemmata.PerfectComm.Iterated
