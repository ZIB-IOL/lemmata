module

public import Lemmata.TspBounds.TspKit.PrismClip

@[expose] public section

namespace Lemmata.TspBounds

/-! A sufficient pair of linear inequalities on unregularized endpoints.
The reciprocal coefficients need not themselves be computed by the verifier. -/
noncomputable section
namespace Prism.Warp
open TspKit LogChord Shifted Tensor Tensor.Pack Real Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {y : Core ℝ} {B : Rim ℝ}

def Good (f g : ℝ → ℝ) : Prop :=
  g 0 ≤ 21*f 0 ∧ 2*f 1 ≤ 9*f 0+g 0

def Check (y : Core ℝ) (B : Rim ℝ) (i : Fin 6) (d : Signs) :=
  Good (fun x => fair (Function.update y i x) B d)
    (fun x => fair (Function.update y i x) B (shift (delta i) d))
def Conditions := ∀ y : Core ℝ, (∀ j, kept (y j)) → ∀ B : Rim ℝ,
  (∀ j, narrow (B j)) → ∀ i d, Check y B i d

def term (y : Core ℝ) (B : Rim ℝ) (i : Fin 6) (d : Signs) (x : ℝ) :=
  Tensor.sample (Function.update y i x) B d

lemma Check.good {i d} (h : Check y B i d) :
    Good (term y B i d) (term y B i (shift (delta i) d)) := by
  unfold Check Good at h
  simp only [Good,term,Tensor.sample]
  constructor <;> linarith only [h.1,h.2,LocalTest.tiny_pos]

lemma term_pos (hy : ∀ j, allowed (y j)) (hb : ∀ j, bounded (B j)) (i d) {x}
    (hx : allowed x) : 0 < term y B i d x := by
  refine Tensor.sample_pos (fun j => ?_) hb d
  by_cases he : j = i
  · subst j;rw [Function.update_self];exact hx
  rw [Function.update_of_ne he];exact hy j

lemma term_pair (hy : ∀ j, allowed (y j)) (hb : ∀ j, bounded (B j)) (i d) :
    Reciprocal (term y B i d) (term y B i (shift (delta i) d)) := by
  unfold term Tensor.sample
  refine Reciprocal.add (Reciprocal.const LocalTest.tiny_pos.le) ?_
  unfold fair
  apply Reciprocal.sum
  intro h
  simp only [shift_comm (offset h) (delta i)]
  refine Reciprocal.mul (lawH_nn hb h) ?_
  unfold total
  apply Reciprocal.sum
  exact fun p => entry_pair (fun j => (hy j).1) i _ p

lemma as_poly {f g : ℝ → ℝ} (hf : 0 < f 0) (hg : 0 < g 0)
    (hp : Reciprocal f g) (ht : Good f g) (hu : Good g f) :
    ∃ D E F, Shape D E F ∧ ∀ x, f x*g x = poly D E F (X x) := by
  obtain ⟨a,b,c,_,hb,_,he⟩ := hp
  norm_num [Good,(he 0).1,(he 0).2,(he 1).1,(he 1).2] at hf hg ht hu
  refine ⟨_,_,_,of_pair hf hg hb (by linarith) (by linarith) ht.1 hu.1,fun x => ?_⟩
  rw [(he x).1,(he x).2,LogChord.internal]
  unfold poly X
  ring

lemma pair_law (hc : Conditions) (hy : ∀ j, kept (y j)) (hb : ∀ j, narrow (B j))
    (i d) {p : Law A} {x} (hx : allowed x) (h : Dominates (moment x) (moment ∘ T) p) :
    log (term y B i d x * term y B i (shift (delta i) d) x) ≤
    p.integrate (fun j => log (term y B i d (T j) * term y B i (shift (delta i) d) (T j))) := by
  have he (j) := (hy j).ok
  have hg (j) := (hb j).ok
  have ht := (hc y hy B hb i d).good
  have hu := (hc y hy B hb i (shift (delta i) d)).good
  rw [shift_shift] at hu
  have hp (e) := term_pos he hg i e (show allowed 0 by norm_num [allowed])
  obtain ⟨D,E,F,hs,hq⟩ := as_poly (hp d) (hp _) (term_pair he hg i d) ht hu
  simp only [hq]
  exact hs.integral (X_range hx) (v := X ∘ T) (fun j => X_range (T_ok j)) h

lemma update_law (hc : Conditions) (hy : ∀ j, kept (y j)) (hb : ∀ j, narrow (B j))
    (i) {p : Law A} (h : Dominates (moment (y i)) (moment ∘ T) p) :
    score y B ≤ p.integrate (fun j => score (Function.update y i (T j)) B) := by
  let z := fun x => Tensor.sample (Function.update y i x) B
  let e := changeSign (delta i)
  have he (d) : log (z (y i) d * z (y i) (e d)) ≤
      p.integrate (fun j => log (z (T j) d * z (T j) (e d))) :=
    pair_law hc hy hb i d (hy i).ok h
  have hp {x} (hx : allowed x) (d) : 0 < z x d :=
    term_pos (fun j => (hy j).ok) (fun j => (hb j).ok) i d hx
  have hh := expect_le_expect (s := univ) (fun d _ => he d)
  simp only [Law.integrate,expect_sum_comm,← mul_expect,paired_sum e (hp (hy i).ok),
    paired_sum e (hp (T_ok _))] at hh
  have hs : ∑ j, p.p j * (2 * avg z (T j)) = 2 * p.integrate (fun j => avg z (T j)) := by
    rw [Law.integrate,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs] at hh
  have hg : avg z (y i) ≤ p.integrate (fun j => avg z (T j)) := by linarith only [hh]
  simpa only [avg,z,Function.update_eq_self,score] using hg

end Prism.Warp
