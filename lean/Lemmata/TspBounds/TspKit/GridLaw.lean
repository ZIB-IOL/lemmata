module

public import Lemmata.TspBounds.TspKit.ProductLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! Independent rounding at the positions of one packet, followed by
averaging over arbitrary label lists. The resulting product uses the
average grid law, regardless of the initial number of list types. -/
noncomputable section
namespace TspKit.Law
open Finset TspCount
open scoped BigOperators
set_option maxHeartbeats 600000
variable {I A D J : Type} [DecidableEq I] [Fintype I] [Fintype A]
  [Fintype J] [Nonempty J]

def fill (x : I → D) (v : A → D) (s : Finset I) (a : I → A) (i : I) :=
  if i ∈ s then v (a i) else x i

omit [Fintype I] [Fintype A] in
lemma add_value (x : I → D) (v : A → D) (s : Finset I) (i : I) (a : I → A) (b : A) :
    Function.update (fill x v s a) i (v b) =
      fill x v (insert i s) (Function.update a i b) := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill]
  simp [fill,h]

theorem replace (x : I → D) (v : A → D) (f : I → Law A) (F : (I → D) → ℝ)
    {ok : D → Prop} (hx : ∀ i, ok (x i)) (hv : ∀ a, ok (v a))
    (h : ∀ i z, (∀ j, ok (z j)) → z i = x i →
      F z ≤ ∑ b, (f i).p b * F (Function.update z i (v b))) :
    F x ≤ eval f (fun a => F (v ∘ a)) := by
  have H (s : Finset I) : F x ≤ eval f (fun a => F (fill x v s a)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [show ∀ a, fill x v ∅ a = x from fun a => by funext i; simp [fill],eval_const]
      exact le_rfl
    | @insert i s hi ih =>
      refine ih.trans ?_
      rw [← resample f i (fun a => F (fill x v (insert i s) a))]
      refine mono _ (fun a => ?_)
      have hf (j) : ok (fill x v s a j) := by unfold fill; split;exact hv _;exact hx _
      have hh := h i _ hf (by simp [fill,hi])
      simpa only [add_value] using hh
  exact (H univ).trans_eq (by simp only [show ∀ a, fill x v univ a = v ∘ a from
    fun a => by funext j; simp [fill]])

def mix (p : J → Law A) : Law A where
  p a := 𝔼 i, (p i).p a
  nn _ := expect_nonneg fun _ _ => Law.nn _ _
  total := by simp only [← expect_sum_comm,Law.total,Fintype.expect_const]

def iid (p : Law A) (F : (I → A) → ℝ) := eval (fun _ => p) F

theorem distribute (p : J → Law A) (F : (I → A) → ℝ) :
    (𝔼 j : I → J, eval (p ∘ j) F) = iid (mix p) F := by
  unfold iid eval mass mix
  simp only [Function.comp_apply,expect_sum_comm,← expect_mul]
  exact sum_congr rfl fun a _ => congrArg (· * F a) (mean_prod (fun i j => (p j).p (a i)))

theorem expectation (x : J → D) (v : A → D) (p : J → Law A) (F : (I → D) → ℝ)
    {ok : D → Prop} (hx : ∀ i, ok (x i)) (hv : ∀ a, ok (v a))
    (h : ∀ j i z, (∀ k, ok (z k)) → z i = x j →
      F z ≤ ∑ b, (p j).p b * F (Function.update z i (v b))) :
    (𝔼 j : I → J, F (x ∘ j)) ≤ iid (mix p) (fun a => F (v ∘ a)) := by
  rw [← distribute]
  exact expect_le_expect fun j _ => replace (x ∘ j) v (p ∘ j) F
    (fun i => hx (j i)) hv (fun i => h (j i) i)

end TspKit.Law
