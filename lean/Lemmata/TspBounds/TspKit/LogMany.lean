module

public import Lemmata.TspBounds.TspKit.LogLaw
public import Lemmata.TspBounds.TspKit.GridLaw

@[expose] public section

namespace Lemmata.TspBounds

/-! Rounding using arbitrary finite mixtures of the grid pairs. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {A D I J S : Type} [Fintype A] [Fintype S] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J] {μ : D → ℝ} {x : D} {v : A → D} {p : Law A}

lemma Paired.many {z : D → S → ℝ} (h : Paired μ z)
    (hg : Dominates (μ x) (μ ∘ v) p)
    (hx : ∀ s, 0 < z x s) (hv : ∀ i s, 0 < z (v i) s) :
    avg z x ≤ p.integrate (fun i => avg z (v i)) := by
  obtain ⟨e,he⟩ := h
  have hp (s) : log (z x s * z x (e s)) ≤
      p.integrate (fun i => log (z (v i) s * z (v i) (e s))) := by
    obtain ⟨a,b,c,ha,hb,hc,hz⟩ := he s
    simp only [hz]
    exact hg.poly_le ha hb hc (by rw [← hz]; exact mul_pos (hx _) (hx _))
      (fun i => by rw [Function.comp_apply,← hz];exact mul_pos (hv i _) (hv i _))
  have hh := expect_le_expect (s := univ) (fun s _ => hp s)
  simp only [Law.integrate,expect_sum_comm,← mul_expect,paired_sum e hx,paired_sum e (hv _)] at hh
  have hs : ∑ i, p.p i * (2 * avg z (v i)) = 2 * p.integrate (fun i => avg z (v i)) := by
    rw [Law.integrate,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs] at hh
  linarith only [hh]

theorem many_round (z : (I → D) → S → ℝ) {ok : D → Prop}
    (hp : ∀ a, (∀ i, ok (a i)) → ∀ s, 0 < z a s)
    (pair : ∀ a, (∀ i, ok (a i)) → ∀ i, Paired μ (fun y => z (Function.update a i y)))
    {w : J → D} (hw : ∀ j, ok (w j)) (hv : ∀ a, ok (v a))
    (p : J → Law A) (e : ∀ j, Dominates (μ (w j)) (μ ∘ v) (p j)) :
    (𝔼 b : I → J, avg z (w ∘ b)) ≤
      Law.iid (Law.mix p) (fun a => avg z (v ∘ a)) := by
  apply Law.expectation w v p (avg z) hw hv
  intro j i a ha he
  have hh (t) : ∀ s, 0 < z (Function.update a i (v t)) s := by
    refine hp _ fun k => ?_
    by_cases h : k = i
    · subst k; simpa using hv t
    rw [Function.update_of_ne h]; exact ha k
  have ht := (pair a ha i).many (e j)
    (by simpa only [← he,Function.update_eq_self] using hp a ha) hh
  simpa only [avg,Law.integrate,← he,Function.update_eq_self] using ht

end TspKit.LogChord
