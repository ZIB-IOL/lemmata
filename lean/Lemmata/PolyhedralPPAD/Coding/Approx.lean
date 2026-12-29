module

public import Lemmata.PolyhedralPPAD.Coding.Lines
public import Lemmata.PolyhedralPPAD.Coding.ModeWord
public import Lemmata.PolyhedralPPAD.Coding.Noise

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Approximate line laws

Manuscript: proof of `lem:lookup`, first part, with the constraints of the lookup polytope
holding only up to an additive error: "Apply `lem:noise` along the `κ` axes … On every axis
line the aggregate line law has marginal uncertainties at most `3σ + 2ξ`, so two independent
draws from it differ with probability at most `(3σ + 2ξ)/Δ₁ < 1/2` and some line word has
mass above one half. Its symbol at each site of the line has probability above `1/2 − ξ` …
hence the two coincide."

* `TC_of_lines`: a word whose restriction to every axis line is a Reed–Solomon word is a
  tensor-code word.
* `line_chain`: `lem:noise` along the axes, as an induction on the dimension: if
  `u(ℓ t) ≤ a · avg_t' u(ℓ t') + e` on every axis line `ℓ`, then
  `u_i ≤ aⁿ ū + e ∑_{j<n} aʲ`.
* `line_unc`: the line hypothesis of `lem:noise` for a law on Reed–Solomon words whose
  marginals are within `ξ` of the site laws in `ℓ₁`.
* `line_round`: under the same hypothesis, if every site law has uncertainty at most `η` and
  `(η + 2ξ)/Δ₁ + ξ + η < 1`, then the site modes along the line form a Reed–Solomon word.
* `unc_close2`: `|u(q) − u(q')| ≤ 4‖q − q'‖₁` for nonnegative vectors with entries at most `2`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- A word that is a Reed–Solomon word on every axis line is a tensor-code word. -/
theorem TC_of_lines (k : ℕ) : ∀ {n : ℕ} (w : Sites F n → F),
    (∀ ℓ : Line F n, (fun t => w (onLine ℓ t)) ∈ rsCode k) → w ∈ TC k n
  | 0, _, _ => trivial
  | _ + 1, w, hl =>
    ⟨fun y => TC_of_lines k (fun x => w (x, y)) (fun ℓ => hl (Sum.inl (ℓ, y))),
      fun x => hl (Sum.inr x)⟩

lemma avg_unif_zero (u : Sites F 0 → ℝ) (i : Sites F 0) : avg (unif F 0) u = u i := by
  show ∑ j : Unit, (1 : ℝ) * u j = u i
  rw [Fintype.sum_unique, one_mul]
  rfl

lemma avg_unif_succ (n : ℕ) (u : Sites F (n + 1) → ℝ) :
    avg (unif F (n + 1)) u =
      avg (unif F n) fun x => avg (fun _ => (1 : ℝ) / Fintype.card F) fun t => u (x, t) := by
  show ∑ xt : Sites F n × F, unif F n xt.1 * (1 / Fintype.card F) * u xt = _
  rw [Fintype.sum_prod_type]
  unfold avg
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- `lem:noise` along the axes of `Sites F n`. -/
theorem line_chain {a e : ℝ} (ha : 0 ≤ a) : ∀ (n : ℕ) (u : Sites F n → ℝ),
    (∀ (ℓ : Line F n) (t : F), u (onLine ℓ t) ≤
      a * avg (fun _ => (1 : ℝ) / Fintype.card F) (fun t' => u (onLine ℓ t')) + e) →
    ∀ i, u i ≤ a ^ n * avg (unif F n) u + e * ∑ j ∈ range n, a ^ j
  | 0, u, _, i => by rw [avg_unif_zero u i]; simp
  | n + 1, u, h, i => by
    obtain ⟨x, y⟩ := i
    have ih := line_chain ha n (fun x => u (x, y)) (fun ℓ t => h (Sum.inl (ℓ, y)) t) x
    have hrow : ∀ x', u (x', y) ≤
        a * avg (fun _ => (1 : ℝ) / Fintype.card F) (fun t => u (x', t)) + e :=
      fun x' => h (Sum.inr x') y
    have hs := unif_sum (F := F) n
    have havg : avg (unif F n) (fun x => u (x, y)) ≤ a * avg (unif F (n + 1)) u + e := by
      rw [avg_unif_succ]
      unfold avg
      calc ∑ x, unif F n x * u (x, y)
          ≤ ∑ x, unif F n x * (a * avg (fun _ => (1 : ℝ) / Fintype.card F)
              (fun t => u (x, t)) + e) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (unif_nonneg n x)
        _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul, mul_sum]
          congr 1
          refine sum_congr rfl fun x _ => ?_
          unfold avg; rw [mul_sum, mul_sum]; exact sum_congr rfl fun t _ => by ring
    have han : 0 ≤ a ^ n := pow_nonneg ha n
    have := mul_le_mul_of_nonneg_left havg han
    rw [sum_range_succ]
    calc u (x, y) ≤ a ^ n * avg (unif F n) (fun x => u (x, y)) + e * ∑ j ∈ range n, a ^ j := ih
      _ ≤ a ^ n * (a * avg (unif F (n + 1)) u + e) + e * ∑ j ∈ range n, a ^ j := by linarith
      _ = _ := by ring

section Line

variable {W : Type} [Fintype W] {k : ℕ} (val : W → F → F) (hval : ∀ w, val w ∈ rsCode k)

/-- The marginal laws of a law on words, as a family on the line. -/
def margs (lam : W → ℝ) : Fam F F := fun t a => imageProb lam (fun w => val w t) a

include hval in
lemma margs_mem_hull {lam : W → ℝ} (hlam : IsProb lam) : margs val lam ∈ hull (rsCode k) := by
  refine ⟨W, inferInstance, lam, val, hlam.1, hlam.2, hval, ?_⟩
  funext t a
  simp only [margs, imageProb, Finset.sum_apply, Pi.smul_apply, word, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  exact sum_congr rfl fun w _ => by
    by_cases h : val w t = a
    · simp [h]
    · simp [h, Ne.symm h]

/-- The distance parameter of a Reed–Solomon line. -/
noncomputable def D1 (F : Type) [Fintype F] (k : ℕ) : ℝ := 1 - ((k : ℝ) - 1) / Fintype.card F

include hval in
/-- The line hypothesis of `lem:noise` for approximate marginals. -/
theorem line_unc (hk : 0 < k) (hD : 0 < D1 F k) {lam : W → ℝ} (hlam : IsProb lam)
    {p : Fam F F} (hp : ∀ t, IsProb (p t)) {ξ : ℝ}
    (hξ : ∀ t, ∑ a, |imageProb lam (fun w => val w t) a - p t a| ≤ ξ) (t : F) :
    unc (p t) ≤ (1 / D1 F k) * avg (fun _ => (1 : ℝ) / Fintype.card F) (fun t' => unc (p t')) +
      2 * (1 + 1 / D1 F k) * ξ := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine line_hypothesis (hull_diffClosed (rs_zero hk) fun _ hf _ hg => rs_sub hf hg)
    (fun _ => by positivity) (by simp [Fintype.card_ne_zero]) hD
    (hull_distConst (fun _ => by positivity) hD.le fun f hf hne => rs_wt hf hne)
    (margs_mem_hull val hval hlam) hp hξ t

omit [Fintype F] [DecidableEq F] in
lemma IsProb.pair_le {S : Type} [Fintype S] [DecidableEq S] {q : S → ℝ} (hq : IsProb q)
    {a b : S} (hab : a ≠ b) : q a + q b ≤ 1 := by
  have h := sum_le_sum_of_subset_of_nonneg (f := q) (subset_univ {a, b})
    (fun i _ _ => hq.1 i)
  rw [sum_pair hab, hq.2] at h
  exact h

include hval in
/-- Rounding on a line with approximate marginals: the site modes form a Reed–Solomon
word. -/
theorem line_round (hinj : Function.Injective val) (hD : 0 < D1 F k) {lam : W → ℝ}
    (hlam : IsProb lam) {p : Fam F F} (hp : ∀ t, IsProb (p t)) {ξ η : ℝ}
    (hξ : ∀ t, ∑ a, |imageProb lam (fun w => val w t) a - p t a| ≤ ξ)
    (hη : ∀ t, unc (p t) ≤ η) (hsmall : (η + 2 * ξ) / D1 F k + ξ + η < 1)
    {m : F → F} (hm : ∀ t a, p t a ≤ p t (m t)) : m ∈ rsCode k := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hlow := line_lower lam hlam.1 hlam.2 (fun t w => val w t) (fun _ => 1 / Fintype.card F)
    (D1 F k) fun w w' => by
      by_cases hww : w = w'
      · subst hww; simp [diff]
      · have hne : val w - val w' ≠ 0 := fun h => hww (hinj (sub_eq_zero.1 h))
        have := rs_wt (rs_sub (hval w) (hval w')) hne
        unfold wt avg at this
        simp only [diff, hww, if_false, mul_one]
        refine this.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
        simp only [Pi.sub_apply, sub_eq_zero]
  have himg : ∀ t, IsProb (imageProb lam fun w => val w t) := fun t =>
    ⟨fun a => image_nn hlam.1 _ a, image_prob lam _ hlam.2⟩
  have hu : ∀ t, unc (imageProb lam fun w => val w t) ≤ η + 2 * ξ := fun t => by
    have := unc_lipschitz (himg t) (hp t)
    have := (abs_le.1 this).2
    linarith [hξ t, hη t]
  have hsum : ∑ t : F, 1 / (Fintype.card F : ℝ) * unc (imageProb lam fun w => val w t) ≤
      η + 2 * ξ := by
    calc ∑ t : F, 1 / (Fintype.card F : ℝ) * unc (imageProb lam fun w => val w t)
        ≤ ∑ t : F, 1 / (Fintype.card F : ℝ) * (η + 2 * ξ) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t) (by positivity)
      _ = η + 2 * ξ := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have hul : unc lam ≤ (η + 2 * ξ) / D1 F k := by
    rw [le_div_iff₀ hD]; linarith
  obtain ⟨w0, hw0⟩ := mode_exists hlam.1 hlam.2
  have key : m = val w0 := by
    funext t
    by_contra hne
    have h1 := imageProb_ge lam hlam.1 (fun w => val w t) w0
    have h2 : imageProb lam (fun w => val w t) (val w0 t) - p t (val w0 t) ≤ ξ :=
      (le_abs_self _).trans ((single_le_sum (f := fun a =>
        |imageProb lam (fun w => val w t) a - p t a|) (fun a _ => abs_nonneg _)
        (mem_univ (val w0 t))).trans (hξ t))
    have h3 := Coding.mode_ge (hp t) (hm t)
    have h4 := (hp t).pair_le hne
    linarith [hη t]
  rw [key]; exact hval w0

end Line

end Lemmata.PolyhedralPPAD.Coding
