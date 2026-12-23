module

public import Lemmata.TspBounds.TspKit.LogChord

@[expose] public section

namespace Lemmata.TspBounds

/-! Pairing signs gives a polynomial in a single nonnegative
coordinate, even when individual logarithms are not convex in it. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {D S : Type} {z : D → S → ℝ} {μ : D → ℝ} {x l r : D} {q : ℝ}

def Paired (μ : D → ℝ) (z : D → S → ℝ) : Prop :=
  ∃ e : S ≃ S, ∀ d : S, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    ∀ x, z x d*z x (e d) = poly a b c (μ x)

def avg [Fintype S] (z : D → S → ℝ) (x : D) := 𝔼 s, log (z x s)

lemma paired_sum [Fintype S] (e : S ≃ S) (hx : ∀ s, 0 < z x s) :
    (𝔼 s, log (z x s * z x (e s))) = 2*avg z x := by
  have he : (𝔼 s, log (z x (e s))) = 𝔼 s, log (z x s) :=
    Fintype.expect_equiv e _ _ fun _ => rfl
  simp only [log_mul (hx _).ne' (hx _).ne',expect_add_distrib,he,avg,two_mul]

theorem Paired.chord [Fintype S] (h : Paired μ z) (hg : Fits (μ x) (μ l) (μ r) q)
    (hx : ∀ s, 0 < z x s) (hl : ∀ s, 0 < z l s) (hr : ∀ s, 0 < z r s) :
    avg z x ≤ blend q (avg z l) (avg z r) := by
  obtain ⟨e,he⟩ := h
  have h (s) : log (z x s*z x (e s)) ≤
      blend q (log (z l s*z l (e s))) (log (z r s*z r (e s))) := by
    obtain ⟨a,b,c,ha,hb,hc,hz⟩ := he s
    rw [hz,hz,hz]
    exact upper hg ha hb hc (by rw [← hz]; exact mul_pos (hx _) (hx _))
      (by rw [← hz]; exact mul_pos (hl _) (hl _)) (by rw [← hz]; exact mul_pos (hr _) (hr _))
  have hh := expect_le_expect (s := univ) (fun s _ => h s)
  simp only [blend,expect_add_distrib,← mul_expect,paired_sum e hx,paired_sum e hl,paired_sum e hr] at hh
  unfold blend
  linarith

def inside (y : ℝ) := y/(1+y^2)
def outside (h : ℝ) := 1-h^2

lemma internal (a b c y : ℝ) :
    ((a+b*y+c*y^2)/(1+y^2))*((c+b*y+a*y^2)/(1+y^2)) =
    poly (a*c) ((a+c)*b) (b^2+(a-c)^2) (inside y) := by
  have hz : 0 < 1+y^2 := by positivity
  unfold poly inside
  field_simp
  ring

lemma external (a b h : ℝ) :
    (a+b*h)*(a-b*h) = poly (a^2-b^2) (b^2) 0 (outside h) := by
  unfold poly outside
  ring

lemma paired_in {z : ℝ → S → ℝ} (e : S ≃ S) (h : ∀ d, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    ∀ y, z y d = (a+b*y+c*y^2)/(1+y^2) ∧ z y (e d) = (c+b*y+a*y^2)/(1+y^2)) :
    Paired inside z := by
  refine ⟨e,fun d => ?_⟩
  obtain ⟨a,b,c,ha,hb,hc,hz⟩ := h d
  refine ⟨_,_,_,mul_nonneg ha hc,mul_nonneg (add_nonneg ha hc) hb,
    add_nonneg (sq_nonneg b) (sq_nonneg (a-c)),fun y => ?_⟩
  rw [(hz y).1,(hz y).2,internal]

lemma paired_out {z : ℝ → S → ℝ} (e : S ≃ S) (h : ∀ d, ∃ a b : ℝ, 0 ≤ a+b ∧ 0 ≤ a-b ∧
    ∀ u, z u d = a+b*u ∧ z u (e d) = a-b*u) :
    Paired outside z := by
  refine ⟨e,fun d => ?_⟩
  obtain ⟨a,b,hp,hn,hz⟩ := h d
  refine ⟨_,_,0,show 0 ≤ a^2-b^2 by nlinarith [mul_nonneg hp hn],sq_nonneg b,le_rfl,fun y => ?_⟩
  rw [(hz y).1,(hz y).2,external]

end TspKit.LogChord
