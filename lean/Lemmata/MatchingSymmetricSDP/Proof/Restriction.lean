module

public import Lemmata.MatchingSymmetricSDP.Proof.Matchings

@[expose] public section

/-!
# The contraction of an edge

Contracting the edge `{a, b}` sets its variable to one and the variables of the other edges at
`a` or `b` to zero. Modulo the matching constraints, a polynomial times `x_{ab}` is its
contraction times `x_{ab}`. The facts about substitutions that this uses are in
`Proof/Monomials.lean`.
-/

namespace Lemmata.MatchingSymmetricSDP

open Lemmata.ExtendedFormulations MvPolynomial Equiv

variable {V : Type*} [DecidableEq V]

/-- **Contracting the edge** `{a, b}`: its variable becomes one, the variables of the other edges
at `a` or at `b` become zero, and the other variables stay. -/
noncomputable def restr (a b : V) : MvPolynomial (Edge V) ℝ →ₐ[ℝ] MvPolynomial (Edge V) ℝ :=
  aeval fun e => if e.1 = s(a, b) then 1 else if a ∈ e.1 ∨ b ∈ e.1 then 0 else X e

theorem totalDegree_restr_le (a b : V) (F : MvPolynomial (Edge V) ℝ) :
    (restr a b F).totalDegree ≤ F.totalDegree := by
  refine totalDegree_aeval_le _ (fun e => ?_) F
  split_ifs
  · rw [totalDegree_one]
    exact Nat.zero_le 1
  · rw [totalDegree_zero]
    exact Nat.zero_le 1
  · rw [totalDegree_X]

/-- The contraction of `{a, b}` maps the polynomials in the variables of the clique `S` to
polynomials in the variables of the clique `S ∖ {a, b}`. -/
theorem restr_mem_supported {S : Finset V} (a b : V) {F : MvPolynomial (Edge V) ℝ}
    (hF : F ∈ supported ℝ (edgesIn S)) :
    restr a b F ∈ supported ℝ (edgesIn (S \ {a, b})) := by
  refine aeval_mem_of_supported _ (fun e he => ?_) hF
  split_ifs with h1 h2
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _
  · rw [X_mem_supported]
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [not_or] at h2
    exact ⟨he x hx, fun e' => h2.1 (e' ▸ hx), fun e' => h2.2 (e' ▸ hx)⟩

/-- For a variable of the clique, `(x_e - x_e|_{ab}) x_{ab}` is a derivation of degree two. -/
theorem X_sub_restr_mul_mem {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) {e : Edge V}
    (he : e ∈ edgesIn S) : (X e - restr a b (X e)) * edgeVar a b ∈ derivations S 2 := by
  rw [restr, aeval_X]
  by_cases h1 : e.1 = s(a, b)
  · rw [ite_eq_left h1, X_eq_edgeVar_of_eq h1]
    have h := mul_sq_sub_mem (d := 2) ha hb (q := 1) (by rw [totalDegree_one])
    have e1 : (edgeVar a b - 1) * edgeVar a b = 1 * (edgeVar a b ^ 2 - edgeVar a b) := by ring
    rw [e1]
    exact h
  · rw [ite_eq_right h1]
    by_cases ha' : a ∈ e.1
    · rw [ite_eq_left (Or.inl ha'), sub_zero]
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp ha'
      have hyb : y ≠ b := fun hh => h1 (by rw [hy, hh])
      have hyS : y ∈ S := he y (by rw [hy]; exact Sym2.mem_mk_right a y)
      have h := mul_edgeVar_mul_edgeVar_mem (d := 2) ha hyS hb hyb (q := 1)
        (by rw [totalDegree_one])
      rw [X_eq_edgeVar_of_eq hy]
      rwa [one_mul] at h
    · by_cases hb' : b ∈ e.1
      · rw [ite_eq_left (Or.inr hb'), sub_zero]
        obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hb'
        have hya : y ≠ a := fun hh => h1 (by rw [hy, hh, Sym2.eq_swap])
        have hyS : y ∈ S := he y (by rw [hy]; exact Sym2.mem_mk_right b y)
        have h := mul_edgeVar_mul_edgeVar_mem (d := 2) hb hyS ha hya (q := 1)
          (by rw [totalDegree_one])
        rw [X_eq_edgeVar_of_eq hy, edgeVar_comm a b]
        rwa [one_mul] at h
      · rw [ite_eq_right (by rw [not_or]; exact ⟨ha', hb'⟩), sub_self, zero_mul]
        exact Submodule.zero_mem _

/-- For a product of variables of the clique, `m x_{ab}` is congruent to `m|_{ab} x_{ab}`. -/
theorem mono_mul_sub_restr_mem {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ m : Multiset (Edge V), (∀ e ∈ m, e ∈ edgesIn S) →
      mono m * edgeVar a b - restr a b (mono m) * edgeVar a b ∈
        derivations S (Multiset.card m + 1) := by
  intro m
  induction m using Multiset.induction with
  | empty =>
    intro _
    rw [mono_zero, map_one, sub_self]
    exact Submodule.zero_mem _
  | cons e m ih =>
    intro hS
    have hm := ih fun e' he' => hS e' (Multiset.mem_cons_of_mem he')
    have he := hS e (Multiset.mem_cons_self e m)
    have e1 : mono (e ::ₘ m) * edgeVar a b - restr a b (mono (e ::ₘ m)) * edgeVar a b =
        X e * (mono m * edgeVar a b - restr a b (mono m) * edgeVar a b) +
          restr a b (mono m) * ((X e - restr a b (X e)) * edgeVar a b) := by
      rw [mono_cons, map_mul]
      ring
    rw [e1, Multiset.card_cons]
    refine Submodule.add_mem _ ?_ ?_
    · have h := mul_mem_derivations hm (q := X e) (e := 1) (totalDegree_X e).le
      exact derivations_mono S (by omega) h
    · have h := mul_mem_derivations (X_sub_restr_mul_mem ha hb he) (q := restr a b (mono m))
        (e := Multiset.card m) ((totalDegree_restr_le a b _).trans (totalDegree_mono_le m))
      exact derivations_mono S (by omega) h

/-- **Contraction.** For a polynomial `L` of degree at most `d` in the variables of the clique,
`L x_{ab}` is congruent to `L|_{ab} x_{ab}` by a derivation of degree `d + 1`. -/
theorem mul_sub_restr_mem {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) {d : ℕ}
    {L : MvPolynomial (Edge V) ℝ} (hL : L ∈ supported ℝ (edgesIn S)) (hd : L.totalDegree ≤ d) :
    L * edgeVar a b - restr a b L * edgeVar a b ∈ derivations S (d + 1) := by
  let Φ : MvPolynomial (Edge V) ℝ →ₗ[ℝ] MvPolynomial (Edge V) ℝ :=
    LinearMap.mulRight ℝ (edgeVar a b) -
      (LinearMap.mulRight ℝ (edgeVar a b)).comp (restr a b).toLinearMap
  refine mem_of_mono_mem ((derivations S (d + 1)).comap Φ) (edgesIn S) d (fun m hm hS => ?_) hL hd
  change mono m * edgeVar a b - restr a b (mono m) * edgeVar a b ∈ derivations S (d + 1)
  exact derivations_mono S (by omega) (mono_mul_sub_restr_mem ha hb m hS)

end Lemmata.MatchingSymmetricSDP
