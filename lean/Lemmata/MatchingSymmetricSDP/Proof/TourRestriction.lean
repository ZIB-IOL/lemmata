module

public import Lemmata.MatchingSymmetricSDP.Proof.TourDerivations

@[expose] public section

/-!
# Tours of smaller sets and the contraction of a cell

A tour of the vertices `S` through the positions `T` and a new vertex at a new position form a
tour of the larger sets, and sets of the same size have a tour. Contracting the cell `(a, b)`
sets its variable to one and the variables of the other cells with the vertex `a` or the position
`b` to zero. Modulo the tour constraints, a polynomial times `x_{a,b}` is its contraction times
`x_{a,b}`.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial Equiv

variable {U P : Type*} [DecidableEq U] [DecidableEq P]

/-! ### Tours of smaller sets -/

/-- A tour of `S` and `T`, extended by a new vertex `a` at a new position `b`, is a tour of
`S ∪ {a}` and `T ∪ {b}`. -/
theorem bijOn_update {S : Finset U} {T : Finset P} {ν : U → P} (hν : Set.BijOn ν S T) {a : U}
    {b : P} (ha : a ∉ S) (hb : b ∉ T) :
    Set.BijOn (Function.update ν a b) (insert a S : Finset U) (insert b T : Finset P) := by
  have h1 : Set.BijOn (Function.update ν a b) S T :=
    hν.congr fun x hx => by
      have hx' : x ∈ S := hx
      have hne : x ≠ a := fun e => ha (e ▸ hx')
      exact (Function.update_of_ne hne b ν).symm
  have h2 := h1.insert (a := a) (by
    rw [Function.update_self]
    exact hb)
  rwa [Function.update_self, ← Finset.coe_insert, ← Finset.coe_insert] at h2

/-- Sets of vertices and of positions of the same size have a tour. -/
theorem exists_bijOn [Nonempty P] :
    ∀ (n : ℕ) (S : Finset U) (T : Finset P), S.card = n → T.card = n →
      ∃ π : U → P, Set.BijOn π S T := by
  intro n
  induction n with
  | zero =>
    intro S T hS hT
    rw [Finset.card_eq_zero] at hS hT
    refine ⟨fun _ => Classical.arbitrary P, ?_⟩
    rw [hS, hT, Finset.coe_empty, Finset.coe_empty]
    exact Set.bijOn_empty _
  | succ n ih =>
    intro S T hS hT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨ν, hν⟩ := ih (S.erase a) (T.erase b)
      (by rw [Finset.card_erase_of_mem ha]; omega) (by rw [Finset.card_erase_of_mem hb]; omega)
    refine ⟨Function.update ν a b, ?_⟩
    have h := bijOn_update hν (Finset.notMem_erase a S) (Finset.notMem_erase b T)
    rwa [Finset.insert_erase ha, Finset.insert_erase hb] at h

/-- The value of a polynomial in the variables of `S` and `T` at a tour does not change when a
vertex outside `S` is moved. -/
theorem eval_update {S : Finset U} {T : Finset P} {a : U} (ha : a ∉ S) (b : P) (ν : U → P)
    {p : MvPolynomial (U × P) ℝ} (hp : p ∈ supported ℝ (cellsIn S T)) :
    eval (tourPoint (Function.update ν a b)) p = eval (tourPoint ν) p := by
  refine eval_congr_of_supported hp fun e he => ?_
  have hne : e.1 ≠ a := fun h => ha (h ▸ he.1)
  simp only [tourPoint, Function.update_of_ne hne]

/-! ### The contraction of a cell -/

/-- **Contracting the cell** `(a, b)`: its variable becomes one, the variables of the other cells
with the vertex `a` or the position `b` become zero, and the other variables stay. -/
noncomputable def restr (a : U) (b : P) : MvPolynomial (U × P) ℝ →ₐ[ℝ] MvPolynomial (U × P) ℝ :=
  aeval fun e => if e = (a, b) then 1 else if e.1 = a ∨ e.2 = b then 0 else X e

theorem totalDegree_restr_le (a : U) (b : P) (F : MvPolynomial (U × P) ℝ) :
    (restr a b F).totalDegree ≤ F.totalDegree := by
  refine totalDegree_aeval_le _ (fun e => ?_) F
  split_ifs
  · rw [totalDegree_one]
    exact Nat.zero_le 1
  · rw [totalDegree_zero]
    exact Nat.zero_le 1
  · rw [totalDegree_X]

/-- The contraction of `(a, b)` maps the polynomials in the variables of `S` and `T` to
polynomials in the variables of `S ∖ {a}` and `T ∖ {b}`. -/
theorem restr_mem_supported {S : Finset U} {T : Finset P} (a : U) (b : P)
    {F : MvPolynomial (U × P) ℝ} (hF : F ∈ supported ℝ (cellsIn S T)) :
    restr a b F ∈ supported ℝ (cellsIn (S.erase a) (T.erase b)) := by
  refine aeval_mem_of_supported _ (fun e he => ?_) hF
  split_ifs with h1 h2
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _
  · rw [X_mem_supported]
    rw [not_or] at h2
    exact ⟨Finset.mem_erase.mpr ⟨h2.1, he.1⟩, Finset.mem_erase.mpr ⟨h2.2, he.2⟩⟩

/-- For a variable of a cell of `S` and `T`, `(x_e - x_e|_{ab}) x_{a,b}` is a derivation of
degree two. -/
theorem X_sub_restr_mul_mem {S : Finset U} {T : Finset P} {a : U} {b : P} (ha : a ∈ S)
    (hb : b ∈ T) {e : U × P} (he : e ∈ cellsIn S T) :
    (X e - restr a b (X e)) * X (a, b) ∈ tourDerivations S T 2 := by
  obtain ⟨u, i⟩ := e
  have huS : u ∈ S := he.1
  have hiT : i ∈ T := he.2
  rw [restr, aeval_X]
  by_cases h1 : (u, i) = (a, b)
  · rw [ite_eq_left h1, h1]
    have h := mul_sq_sub_mem (S := S) (T := T) (d := 2) ha hb (q := 1) (by rw [totalDegree_one])
    have e1 : ((X (a, b) : MvPolynomial (U × P) ℝ) - 1) * X (a, b) =
        1 * (X (a, b) ^ 2 - X (a, b)) := by ring
    rw [e1]
    exact h
  · rw [ite_eq_right h1]
    by_cases hu : u = a
    · have hib : i ≠ b := fun h => h1 (by rw [hu, h])
      rw [ite_eq_left (Or.inl hu), sub_zero, hu]
      have h := mul_row_mem (S := S) (T := T) (d := 2) ha hiT hb hib (q := 1)
        (by rw [totalDegree_one])
      rwa [one_mul] at h
    · by_cases hi : i = b
      · rw [ite_eq_left (Or.inr hi), sub_zero, hi]
        have h := mul_col_mem (S := S) (T := T) (d := 2) huS ha hb hu (q := 1)
          (by rw [totalDegree_one])
        rwa [one_mul] at h
      · rw [ite_eq_right (by rw [not_or]; exact ⟨hu, hi⟩), sub_self, zero_mul]
        exact Submodule.zero_mem _

/-- For a product of variables of cells of `S` and `T`, `m x_{a,b}` is congruent to
`m|_{ab} x_{a,b}`. -/
theorem mono_mul_sub_restr_mem {S : Finset U} {T : Finset P} {a : U} {b : P} (ha : a ∈ S)
    (hb : b ∈ T) :
    ∀ m : Multiset (U × P), (∀ e ∈ m, e ∈ cellsIn S T) →
      mono m * X (a, b) - restr a b (mono m) * X (a, b) ∈
        tourDerivations S T (Multiset.card m + 1) := by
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
    have e1 : mono (e ::ₘ m) * X (a, b) - restr a b (mono (e ::ₘ m)) * X (a, b) =
        X e * (mono m * X (a, b) - restr a b (mono m) * X (a, b)) +
          restr a b (mono m) * ((X e - restr a b (X e)) * X (a, b)) := by
      rw [mono_cons, map_mul]
      ring
    rw [e1, Multiset.card_cons]
    refine Submodule.add_mem _ ?_ ?_
    · have h := mul_mem hm (q := X e) (e := 1) (totalDegree_X e).le
      exact derivations_mono S T (by omega) h
    · have h := mul_mem (X_sub_restr_mul_mem ha hb he) (q := restr a b (mono m))
        (e := Multiset.card m) ((totalDegree_restr_le a b _).trans (totalDegree_mono_le m))
      exact derivations_mono S T (by omega) h

/-- **Contraction.** For a polynomial `L` of degree at most `d` in the variables of `S` and `T`,
`L x_{a,b}` is congruent to `L|_{ab} x_{a,b}` by a derivation of degree `d + 1`. -/
theorem mul_sub_restr_mem {S : Finset U} {T : Finset P} {a : U} {b : P} (ha : a ∈ S)
    (hb : b ∈ T) {d : ℕ} {L : MvPolynomial (U × P) ℝ} (hL : L ∈ supported ℝ (cellsIn S T))
    (hd : L.totalDegree ≤ d) :
    L * X (a, b) - restr a b L * X (a, b) ∈ tourDerivations S T (d + 1) := by
  let Φ : MvPolynomial (U × P) ℝ →ₗ[ℝ] MvPolynomial (U × P) ℝ :=
    LinearMap.mulRight ℝ (X (a, b)) -
      (LinearMap.mulRight ℝ (X (a, b))).comp (restr a b).toLinearMap
  refine mem_of_mono_mem ((tourDerivations S T (d + 1)).comap Φ) (cellsIn S T) d
    (fun m hm hS => ?_) hL hd
  change mono m * X (a, b) - restr a b (mono m) * X (a, b) ∈ tourDerivations S T (d + 1)
  exact derivations_mono S T (by omega) (mono_mul_sub_restr_mem ha hb m hS)

end Lemmata.MatchingSymmetricSDP.Tour
