module

public import Lemmata.PerfectComm.Multi.Compress

/-! Two consecutive stages use the discounted weights of the first
output. Both sets of records are lifted back to the original weights. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V : Finset α}
  {P : Promise α} {b e a t t' k c : ℕ}

lemma twice (go : CanDiscount G b a t (256*k) c) (limit : a*b ≤ 4*k) :
    CanDiscount G (2*b) a (2*t) (128*k) (c+c) := by
  intro w V P nn legal inside
  apply (go nn legal inside).bind
  intro Q sub left
  obtain ⟨X,xv,l,logs,len,live,old⟩ := left.result
  have nl := damp_nn nn a l
  apply (go nl (sub.trans legal) live).mono le_rfl
  intro R _ right
  obtain ⟨U,ux,r,sparse,size,inU,low⟩ := right.result
  have bound : l.length ≤ b+b := by rw [slot_total]; exact Nat.add_le_add (len true) (len false)
  have budget : 128*k + a*l.length ≤ 256*k := by
    have cost := Nat.mul_le_mul_left a bound
    rw [mul_add] at cost
    omega
  have le := (damp_total nn a l X).trans (nn.mono xv)
  have lift := step_original nn le budget sparse
  have lift' := logs.mono (div_le_div_of_nonneg_left (nn.pos V) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega : 128*k ≤ 256*k)))
  refine ⟨U,ux.trans xv,r ++ l,append_log lift lift',?_,inU,?_⟩
  · intro f
    rw [slot_append,two_mul]
    exact Nat.add_le_add (size f) (len f)
  · rw [damp_append,two_mul,pow_add,← div_div]
    exact low.trans (div_le_div_of_nonneg_right old (by positivity))

theorem increase [Fintype α] (pg : Perfect G) (pk : 8 ≤ k) (bk : b ≤ k)
    (limit : a*b ≤ 4*k) (tk : t ≤ 3*k) (time : t'+2*a+1 ≤ 2*t) (deep : 8*k ≤ e)
    (go : CanDiscount G b a t (256*k) c) :
    CanDiscount G b (2*a) t' e (c+c+46*b*e) := by
  intro w V P nn legal inside
  by_cases pw : 0 < Weighted.mass w V
  · apply (twice go limit nn legal inside).bind
    intro Q sub step
    exact compress pg nn pw (sub.trans legal) pk bk tk time deep step
  · have zero := le_antisymm (le_of_not_gt pw) (nn.pos V)
    apply Sends.now
    exact ⟨V,le_rfl,[],by simp [Logged],by simp [slots],inside,by simp [zero]⟩

end Lemmata.PerfectComm.Multi
