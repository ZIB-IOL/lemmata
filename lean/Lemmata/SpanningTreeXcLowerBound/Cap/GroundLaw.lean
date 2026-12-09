module

public import Lemmata.SpanningTreeXcLowerBound.Cap.Product

@[expose] public section
/-! Two-ground experiment on the ordinary (non-spine) vertices. States are
S, PP, PQ, QP, QQ in that order. All observation identities are exact finite
fiber masses, and apply on arbitrary finite coordinate types. -/
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open scoped Classical
noncomputable section

def theta (p : ℝ) := 1 / (2 * (1-p))
def mixed (p : ℝ) := (1-p)*theta p*(1-theta p)
def overlap (p : ℝ) := p + mixed p
def rho (p : ℝ) := 2 * overlap p
def q (p : ℝ) := p / overlap p

def weight (p : ℝ) : Fin 5 → ℝ := ![p, (1-p)*(theta p)^2, mixed p, mixed p, (1-p)*(1-theta p)^2]
def obsG : Fin 5 → Bool := ![true,true,true,false,false]
def obsX : Fin 5 → Bool := ![true,false,true,false,true]
def marked (z : Fin 5) : Bool := decide (z=0)
def bern (u : ℝ) (s : Bool) : ℝ := if s then u else 1-u

theorem theta_spec {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) :
    0 < theta p ∧ theta p < 1 ∧ (1-p)*theta p = 1/2 := by
  have h : 0 < 2*(1-p) := by linarith
  refine ⟨by exact div_pos one_pos h, (div_lt_one h).2 (by linarith), ?_⟩
  have hn : 1-p ≠ 0 := by linarith
  unfold theta; field_simp [hn]

theorem overlap_pos {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) : 0 < overlap p := by
  obtain ⟨h₁,h₂,_⟩ := theta_spec hp hb
  have : 0 < 1-p := by linarith
  unfold overlap mixed; positivity

theorem mass_nonneg {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (z : Fin 5) : 0 ≤ weight p z := by
  obtain ⟨h₁,h₂,_⟩ := theta_spec hp hb
  have : 0 < 1-p := by linarith
  fin_cases z <;> simp [weight, mixed] <;> positivity

def obsMass (p : ℝ) (g x : Bool) : ℝ :=
  if g then (if x then overlap p else (1-p)*(theta p)^2)
  else (if x then (1-p)*(1-theta p)^2 else mixed p)

/-- The probability of a particular mark after *both* ground bits are observed. -/
def markGiven (p : ℝ) (g x s : Bool) : ℝ :=
  if g && x then bern (q p) s else if s then 0 else 1

theorem joint_atom {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (o : Bool × Bool × Bool) :
    (∑ z : Fin 5, if (obsG z, obsX z, marked z) = o then weight p z else 0) =
      obsMass p o.1 o.2.1 * markGiven p o.1 o.2.1 o.2.2 := by
  have hn := (overlap_pos hp hb).ne'
  rcases o with ⟨g,x,s⟩; cases g <;> cases x <;> cases s <;>
    norm_num [Fin.sum_univ_succ, obsG, obsX, marked, weight, obsMass, markGiven, bern, q] <;>
    field_simp [hn]
  all_goals simp [overlap]

theorem xmark_atom {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (o : Bool × Bool) :
    (∑ z : Fin 5, if (obsX z, marked z) = o then weight p z else 0) =
    (1/2) * (if o.1 then bern (2*p) o.2 else if o.2 then 0 else 1) := by
  obtain ⟨_,_,h⟩ := theta_spec hp hb
  rcases o with ⟨x,s⟩; cases x <;> cases s <;>
    norm_num [Fin.sum_univ_succ, obsX, marked, weight, bern, mixed] <;>
    nlinarith [congrArg (· * theta p) h]

theorem x_atom {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (x : Bool) :
    (∑ z : Fin 5, if obsX z = x then weight p z else 0) = 1/2 := by
  obtain ⟨_,_,h⟩ := theta_spec hp hb
  cases x <;> norm_num [Fin.sum_univ_succ, obsX, weight, mixed] <;>
    nlinarith [congrArg (· * theta p) h]

variable {ι : Type*} [Fintype ι]

/-- Law (i): every particular large ground has the same mass at every level. -/
theorem ground_fiber {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (x : ι → Bool) :
    (∑ z : ι → Fin 5, if obsX ∘ z = x then ∏ i, weight p (z i) else 0) =
      (1/2 : ℝ) ^ Fintype.card ι := by
  simpa using fiber (weight p) obsX (fun _ => 1/2) (x_atom hp hb) x

/-- Joint probability of exact large ground and exact mark vector: the conditional
mark law is independent Bernoulli(2p) on the true bits of the large ground. -/
theorem ground_mark_fiber {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (o : ι → Bool × Bool) :
    (∑ z : ι → Fin 5, if (fun l => (obsX l, marked l)) ∘ z = o then ∏ i, weight p (z i) else 0) =
    (1/2 : ℝ) ^ Fintype.card ι * ∏ i, (if (o i).1 then bern (2*p) (o i).2 else if (o i).2 then 0 else 1) := by
  rw [← Finset.card_univ (α := ι), ← Finset.prod_const (s := Finset.univ) (b := (1/2:ℝ)), ← Finset.prod_mul_distrib]
  exact fiber _ _ _ (xmark_atom hp hb) o

/-- Law (iii), fixed spine: exact two-ground likelihood times the posterior mark law.
The tags' symmetry when the spine is not fixed is a separate combinatorial statement. -/
theorem two_ground_mark_fiber {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (o : ι → Bool × Bool × Bool) :
    (∑ z : ι → Fin 5, if (fun l => (obsG l, obsX l, marked l)) ∘ z = o then ∏ i, weight p (z i) else 0) =
    (∏ i, obsMass p (o i).1 (o i).2.1) * ∏ i, markGiven p (o i).1 (o i).2.1 (o i).2.2 := by
  rw [← Finset.prod_mul_distrib]; exact fiber _ _ _ (joint_atom hp hb) o

end
end Lemmata.SpanningTreeXcLowerBound.Cap
