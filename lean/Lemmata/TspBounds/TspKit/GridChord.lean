module

public import Lemmata.TspBounds.TspKit.GridLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! Round a packet mean to finite grids. Every label gets its own
pair of grid endpoints, which may coincide. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {A J D I S : Type} [Fintype A] [DecidableEq A] [Fintype J] [Nonempty J]
  [DecidableEq I] [Fintype I] [Fintype S]

structure Interval (μ : D → ℝ) (v : A → D) (x : D) where
  l : A
  r : A
  q : ℝ
  fits : Fits (μ x) (μ (v l)) (μ (v r)) q

variable {μ : D → ℝ} {v : A → D} {x : D}

def Interval.law (a : Interval μ v x) : Law A where
  p i := (if i = a.l then 1-a.q else 0)+(if i = a.r then a.q else 0)
  nn i := add_nonneg (ite_nonneg (sub_nonneg.mpr a.fits.q1) le_rfl) (ite_nonneg a.fits.q0 le_rfl)
  total := by simp [sum_add_distrib]

lemma Interval.eval (a : Interval μ v x) (f : A → ℝ) :
    (∑ i, a.law.p i * f i) = blend a.q (f a.l) (f a.r) := by
  simp [law,add_mul,sum_add_distrib,ite_mul,blend]

omit [Fintype I] in
lemma point (z : (I → D) → S → ℝ) {ok : D → Prop} (hp : ∀ a, (∀ i, ok (a i)) → ∀ s, 0 < z a s)
    (pair : ∀ a, (∀ i, ok (a i)) → ∀ i, Paired μ (fun y => z (Function.update a i y)))
    (hv : ∀ a, ok (v a)) (e : Interval μ v x) (i : I) (a : I → D)
    (ha : ∀ j, ok (a j)) (he : a i = x) :
    avg z a ≤ ∑ j, e.law.p j * avg z (Function.update a i (v j)) := by
  have hh (j) : ∀ s, 0 < z (Function.update a i (v j)) s := by
    refine hp _ fun k => ?_
    by_cases h : k = i
    · subst k; simpa using hv j
    rw [Function.update_of_ne h]; exact ha k
  rw [e.eval]
  have hx : Function.update a i x = a := by rw [← he,Function.update_eq_self]
  have := (pair a ha i).chord e.fits (by simpa only [hx] using hp _ ha) (hh _) (hh _)
  simpa only [avg,hx] using this

theorem round (z : (I → D) → S → ℝ) {ok : D → Prop} (hp : ∀ a, (∀ i, ok (a i)) → ∀ s, 0 < z a s)
    (pair : ∀ a, (∀ i, ok (a i)) → ∀ i, Paired μ (fun y => z (Function.update a i y)))
    {w : J → D} (hw : ∀ j, ok (w j)) (hv : ∀ a, ok (v a))
    (e : ∀ j, Interval μ v (w j)) :
    (𝔼 b : I → J, avg z (w ∘ b)) ≤
      Law.iid (Law.mix (fun j => (e j).law)) (fun a => avg z (v ∘ a)) :=
  Law.expectation w v (fun j => (e j).law) (avg z) hw hv (fun j => point z hp pair hv (e j))

end TspKit.LogChord
