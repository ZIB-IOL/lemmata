module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerInstance

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Short answers, measured in the bit size of the *target*. Use the core membership
decoder at exponent `n + K + length(den s)`. Here `K` depends only on the cutoff.
Scaling uses binary arithmetic throughout, so neither the magnitude of the diameter
nor that of the loss coefficient imposes a precision assumption.
-/

noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower
open Superstring.BitCode Complexity Asm OutE MinMax

lemma answer_mono {ι : Type} [Fintype ι] [DecidableEq ι] {X : Set (ι ⊕ Fin 2 → ℝ)}
    {M : Matching ι} {D s α a c : ℝ} (h : Promises X M D s α) (hac : a ≤ c)
    {t : Task} {x : ι ⊕ Fin 2 → ℝ} (hx : Answer t X M D s α a x) :
    Answer t X M D s α c x := by
  obtain ⟨hD, hs, -, hα⟩ := h.pos
  refine ⟨hx.1, ?_⟩
  cases t with
  | gap => exact FirstOrderLE.mono hx.2 (by gcongr)
  | residual =>
    obtain ⟨p, hp, hr⟩ := hx.2
    exact ⟨p, hp, hr.trans (by gcongr)⟩
  | improvement =>
    obtain ⟨p, hp, hr⟩ := hx.2
    exact ⟨p, hp, hr.trans (by gcongr)⟩

lemma precision {a : ℝ} {K : ℕ} (hK : (1 : ℝ) / 2 ^ K ≤ a ^ 2 / 2)
    (n : ℕ) {s : QEnt} (hs : 0 < qval s) :
    (n : ℝ) * (1 / 2 ^ (n + (K + s.2.length))) ≤ a ^ 2 / 2 * qval s := by
  apply (tol_le n _).trans
  rw [pow_add, ← one_div_mul_one_div]
  exact mul_le_mul hK (qval_ge s hs) (by positivity) (by positivity)

lemma scale_sq_le {n : ℕ} (hn : 0 < n) {D : QEnt} (hD : 0 < qval D) :
    (qval (scale n D) : ℝ) ^ 2 ≤ (qval D : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < qval D := by exact_mod_cast hD
  have hq := ceil_sqrt_one hn
  rw [scale_value]
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_self hd.le (by linarith)

theorem lift_sol {b : MICode} {A : MatchingInstance} {p : Parameters}
    (h : Agree1 b A) (hn : 0 < A.H.ne) (hp : Legal p) {c : ℝ} (hc : 0 < c)
    {ys : List QEnt} (hw : RatW A.H.ne ys)
    (hu : ApproxVI (matchRows A.H) A.M ((min c 1) ^ 2 / 2 * qval p.2.1) (ptOf ys A.H.ne)) :
    ∀ t, Sol (pack b p) c t (liftW (scale b.2.1 p.1) ys) := by
  have hd : 0 < b.2.1 := h.ne.symm ▸ hn
  have hp' := pack_promises h hn hp
  unfold ApproxVI at hu
  rw [polyOf_matchRows] at hu
  intro t
  apply (sol_iff h p c t _).mpr
  refine ⟨rat_liftW (scale_pos hd hp.1) hw, ?_⟩
  rw [point_liftW _ hw]
  exact answer_mono hp' (min_le_left c 1)
    (lift_answers hp' A.H.matchingPolytope_convex (scale_sq_le hd hp.1)
      (lt_min hc one_pos) (min_le_right _ _) hu.1 hu.2 t)

/-- One short rational deployment simultaneously solves the three tasks. -/
def Short (I : Code) (c : ℝ) (N : ℕ) : Prop :=
  ∃ xs, bitSize xs ≤ N ∧ ∀ t, Sol I c t xs

theorem short_answers {c : ℝ} (hc : 0 < c) :
    ∃ B : Polynomial ℕ, ∀ {b : MICode} {A : MatchingInstance} {p : Parameters},
      Agree1 b A → 0 < A.H.ne → Legal p →
      Short (pack b p) c (B.eval (bitSize (pack b p))) := by
  have ha := lt_min hc (one_pos : (0 : ℝ) < 1)
  obtain ⟨K, hK⟩ := exists_tol 1 (by positivity : 0 < (min c 1) ^ 2 / 2)
  rw [Nat.cast_one, one_mul] at hK
  obtain ⟨P, hP⟩ := approx1_size
  obtain ⟨Q, hQ⟩ := poly_liftW.output_size
  refine ⟨Q.comp (Polynomial.X + P.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C K)),
    fun {b A p} h hn hp => ?_⟩
  let k := A.H.ne + (K + p.2.1.2.length)
  obtain ⟨ys, hw, hu, hb⟩ := hP h k
  refine ⟨_, ?_, lift_sol h hn hp hc hw (hu.mono (precision hK A.H.ne hp.2.1))⟩
  have hlen : bitSize b + k ≤ 3 * bitSize (pack b p) + K := by
    have h1 := ne_lt_bitSize b
    rw [h.ne] at h1
    have h2 := le_bitSize_snd p.2.1
    have h3 := le_bitSize_fst p.2
    have h4 := le_bitSize_snd p
    rw [bitSize_bools] at h2
    rw [pack, bitSize_prod b (p, _), bitSize_prod p _]
    dsimp only [k]
    omega
  refine (hQ (scale b.2.1 p.1, ys)).trans ?_
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, bitSize_prod]
  apply eval_mono_nat
  apply Nat.add_le_add
  · exact (le_bitSize_snd (pack b p).2).trans (le_bitSize_snd (pack b p))
  · exact hb.trans (eval_mono_nat P hlen)

end Lemmata.PolyhedralPPAD.Performative.Lower
