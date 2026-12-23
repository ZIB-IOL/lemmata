module

public import Lemmata.TspBounds.Weave.Switch
public import Lemmata.TspBounds.Weighted.Six

@[expose] public section

namespace Lemmata.TspBounds

/-!
Charge a list edge first by its parity only. A marked switch also claims
one whole doubled list edge. The global injection is proved separately.
The check exterior is always charged at its full traversal count.
-/
noncomputable section
namespace Weave
open TspWeighted (Reading valid odd odd_false odd_add)

def unitCost : ℕ := 104000
def arm : ℕ := 2912002
def rail : ℕ := 1144000
def link : ℕ := 2496000
def side : ℕ := 4992000
def base : ℕ := 10712004
def armFloor (a : ℕ) := if odd a then arm else 2*(arm-1)
def claim (x y r v : ℕ) : Prop :=
  odd x = false ∧ odd y = false ∧ (r = 0 ∨ v = 0)
instance (x y r v) : Decidable (claim x y r v) := by unfold claim; infer_instance

def charge (a b r x y v : ℕ) :=
  armFloor a + armFloor b + rail*r +
    link/2*(x%2+y%2) + (if claim x y r v then 2*link else 0) + side/2*v

def view (x y p q : ℕ) : Reading := (odd x,odd y,odd p,odd q)
def bill (t : Bool) (x y p q : ℕ) := base + unitCost*toll t (view x y p q)

lemma odd_mod (x : ℕ) : (odd x).toNat = x%2 := by
  by_cases h : x%2=1
  · simp [odd,h]
  · have he : x%2=0 := by omega
    simp [odd,he]

lemma odd_split {a r x : ℕ} (h : Even (a+r+x)) : odd x = (odd a ^^ odd r) := by
  rw [← odd_add]
  have he := odd_false.mpr h
  rw [odd_add] at he
  exact (by decide +kernel : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ he

set_option maxHeartbeats 3000000 in
theorem aligned {a b r s x y p q : ℕ}
    (hx : odd x = (odd a ^^ odd r)) (hy : odd y = (odd a ^^ odd s))
    (hp : odd p = (odd b ^^ odd r)) (hq : odd q = (odd b ^^ odd s))
    (hv : 0 < r+s+(p+q)) :
    valid (view x y p q) ∧ bill false x y p q ≤ charge a b (r+s) x y (p+q) := by
  have hr := odd_mod r
  have hs := odd_mod s
  have h₁ := odd_mod p
  have h₂ := odd_mod q
  rw [hp] at h₁
  rw [hq] at h₂
  unfold bill view valid toll charge claim armFloor base unitCost arm rail link side
  rw [← odd_mod x,← odd_mod y]
  simp only [hx,hy,hp,hq]
  cases ha : odd a <;> cases hb : odd b <;> cases hrr : odd r <;> cases hss : odd s <;>
    simp [hb,hrr,hss] at hr hs h₁ h₂ ⊢ <;> (try split_ifs) <;> omega

theorem assess {a b r s x y : ℕ} {v : Bool → ℕ} (t : Bool)
    (hx : odd x = (odd a ^^ odd r)) (hy : odd y = (odd a ^^ odd s))
    (hp : odd (v t) = (odd b ^^ odd r)) (hq : odd (v (!t)) = (odd b ^^ odd s))
    (hv : 0 < r+s+(v false+v true)) :
    valid (view x y (v false) (v true)) ∧
    bill t x y (v false) (v true) ≤ charge a b (r+s) x y (v false+v true) := by
  cases t
  · exact aligned hx hy hp hq hv
  · rw [add_comm (v false)] at hv ⊢
    simp only [Bool.not_true] at hq
    obtain ⟨he,h⟩ := aligned hx hy hp hq hv
    suffices ∀ x y p q : Bool, valid (x,y,p,q) →
        valid (x,y,q,p) ∧ toll true (x,y,q,p) = toll false (x,y,p,q) by
      obtain ⟨hu,hh⟩ := this _ _ _ _ he
      exact ⟨hu,by unfold bill view at *; rw [hh]; exact h⟩
    decide +kernel

end Weave
