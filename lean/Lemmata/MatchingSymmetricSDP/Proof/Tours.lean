module

public import Lemmata.MatchingSymmetricSDP.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Tours and their values

The optimum of a metric instance is attained when there is a tour. The value of a tour is the
length of the closed walk through the list of the vertices in the order of their positions. For
distances with the triangle inequality, omitting vertices from a walk does not make it longer;
this is used to turn a tour of the doubled instance into a tour of the instance.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open Equiv

variable {V : Type*}

/-! ### The optimum -/

theorem tourOpt_le {n : ℕ} (d : V → V → ℝ) (σ : V ≃ Fin n) : tourOpt n d ≤ tourValue d σ :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) σ

theorem le_tourOpt {n : ℕ} [Nonempty (V ≃ Fin n)] (d : V → V → ℝ) {c : ℝ}
    (h : ∀ σ : V ≃ Fin n, c ≤ tourValue d σ) : c ≤ tourOpt n d :=
  le_ciInf h

/-- The optimum is the value of a tour, if there is a tour. -/
theorem exists_tourValue_eq_tourOpt {n : ℕ} [Nonempty (V ≃ Fin n)] (d : V → V → ℝ) :
    ∃ σ : V ≃ Fin n, tourValue d σ = tourOpt n d := by
  obtain ⟨σ₀, h₀⟩ := Finite.exists_min fun σ : V ≃ Fin n => tourValue d σ
  exact ⟨σ₀, le_antisymm (le_tourOpt d h₀) (tourOpt_le d σ₀)⟩

/-! ### Walks -/

/-- The length of the walk from `x` through the vertices of the list `l` to `y`. -/
def walk (d : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => d x y
  | a :: l, y => d x a + walk d a l y

theorem walk_nil (d : V → V → ℝ) (x y : V) : walk d x [] y = d x y := rfl

theorem walk_cons (d : V → V → ℝ) (x a : V) (l : List V) (y : V) :
    walk d x (a :: l) y = d x a + walk d a l y := rfl

/-- Entering a walk through an additional vertex does not make it shorter. -/
theorem walk_le_add {d : V → V → ℝ} (hd : IsMetric d) (x a : V) (l : List V) (y : V) :
    walk d x l y ≤ d x a + walk d a l y := by
  cases l with
  | nil => exact hd.2.2 x a y
  | cons b l =>
    rw [walk_cons, walk_cons]
    have := hd.2.2 x a b
    linarith

/-- **Shortcutting.** Omitting vertices from a walk does not make it longer. -/
theorem walk_sublist {d : V → V → ℝ} (hd : IsMetric d) {l' l : List V} (h : l'.Sublist l) :
    ∀ x y, walk d x l' y ≤ walk d x l y := by
  induction h with
  | slnil => exact fun x y => le_rfl
  | cons a _ ih =>
    intro x y
    refine (walk_le_add hd x a _ y).trans ?_
    rw [walk_cons]
    linarith [ih a y]
  | cons_cons a _ ih =>
    intro x y
    rw [walk_cons, walk_cons]
    linarith [ih a y]

/-- The length of the closed walk through the vertices of a list. -/
def cycleCost (d : V → V → ℝ) : List V → ℝ
  | [] => 0
  | x :: l => walk d x l x

/-! ### The value of a tour as the length of a closed walk -/

theorem nextPos_castSucc {m : ℕ} (i : Fin m) : nextPos i.castSucc = i.succ := by
  apply Fin.ext
  change (i.1 + 1) % (m + 1) = i.1 + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem nextPos_last (m : ℕ) : nextPos (Fin.last m) = 0 := by
  apply Fin.ext
  change (m + 1) % (m + 1) = 0
  exact Nat.mod_self _

theorem walk_ofFn (d : V → V → ℝ) :
    ∀ (m : ℕ) (f : Fin (m + 1) → V) (y : V),
      walk d (f 0) (List.ofFn fun i : Fin m => f i.succ) y =
        ∑ i : Fin m, d (f i.castSucc) (f i.succ) + d (f (Fin.last m)) y := by
  intro m
  induction m with
  | zero =>
    intro f y
    simp [walk]
  | succ m ih =>
    intro f y
    rw [List.ofFn_succ, walk_cons, ih (fun i => f i.succ) y, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc, add_assoc]

theorem sum_nextPos (d : V → V → ℝ) (m : ℕ) (f : Fin (m + 1) → V) :
    ∑ i : Fin (m + 1), d (f i) (f (nextPos i)) = cycleCost d (List.ofFn f) := by
  rw [List.ofFn_succ, cycleCost, walk_ofFn, Fin.sum_univ_castSucc, nextPos_last]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [nextPos_castSucc]

/-- The value of a tour is the length of the closed walk through the vertices in the order of
their positions. -/
theorem tourValue_eq_cycleCost (d : V → V → ℝ) {n : ℕ} (σ : V ≃ Fin n) :
    tourValue d σ = cycleCost d (List.ofFn fun i => σ.symm i) := by
  cases n with
  | zero => simp [tourValue, cycleCost]
  | succ m => exact sum_nextPos d m fun i => σ.symm i

/-- A list of all vertices without repetitions is the list of the vertices of a tour in the order
of their positions. -/
theorem exists_equiv_of_list [DecidableEq V] {n : ℕ} (l : List V) (nd : l.Nodup)
    (h : ∀ v, v ∈ l) (hlen : l.length = n) :
    ∃ σ : V ≃ Fin n, (List.ofFn fun i => σ.symm i) = l := by
  subst hlen
  refine ⟨(List.Nodup.getEquivOfForallMemList l nd h).symm, ?_⟩
  rw [Equiv.symm_symm]
  exact List.ofFn_get l

/-- A list of all vertices without repetitions has as many entries as there are vertices. -/
theorem length_eq_card [Fintype V] [DecidableEq V] (l : List V) (nd : l.Nodup)
    (h : ∀ v, v ∈ l) : l.length = Fintype.card V := by
  have := Fintype.card_congr (List.Nodup.getEquivOfForallMemList l nd h)
  rwa [Fintype.card_fin] at this

/-! ### The doubled instance -/

theorem isMetric_doubleMetric {d : V → V → ℝ} (hd : IsMetric d) : IsMetric (doubleMetric d) :=
  ⟨fun x y => hd.1 x.1 y.1, fun x => hd.2.1 x.1, fun x y z => hd.2.2 x.1 y.1 z.1⟩

theorem walk_doubleMetric (d : V → V → ℝ) (l : List (V × Fin 2)) :
    ∀ x y : V × Fin 2, walk (doubleMetric d) x l y = walk d x.1 (l.map Prod.fst) y.1 := by
  induction l with
  | nil => exact fun x y => rfl
  | cons a l ih =>
    intro x y
    rw [walk_cons, List.map_cons, walk_cons, ih a y]
    rfl

theorem cycleCost_doubleMetric (d : V → V → ℝ) (l : List (V × Fin 2)) :
    cycleCost (doubleMetric d) l = cycleCost d (l.map Prod.fst) := by
  cases l with
  | nil => rfl
  | cons x l => exact walk_doubleMetric d l x x

/-- **Every tour of the doubled instance is at least as long as a tour of the instance.** Keep,
of the two copies of every vertex, the one with the same second component as the vertex at the
first position; the remaining vertices in the order of their positions form a tour of the
instance, and by the triangle inequality it is not longer. -/
theorem exists_tourValue_le_double [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (hd : IsMetric d) {n : ℕ} (τ : V × Fin 2 ≃ Fin (n * 2)) :
    ∃ σ : V ≃ Fin n, tourValue d σ ≤ tourValue (doubleMetric d) τ := by
  obtain ⟨L, hL⟩ : ∃ L : List (V × Fin 2), L = List.ofFn fun j => τ.symm j := ⟨_, rfl⟩
  have hLnd : L.Nodup := by
    rw [hL]
    exact List.nodup_ofFn.mpr τ.symm.injective
  have hLmem : ∀ x, x ∈ L := fun x => by
    rw [hL]
    exact List.mem_ofFn.mpr ⟨τ x, τ.symm_apply_apply x⟩
  have hcard : Fintype.card V = n := by
    have h1 := Fintype.card_congr τ
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  rw [tourValue_eq_cycleCost (doubleMetric d) τ, cycleCost_doubleMetric, ← hL]
  cases L with
  | nil =>
    have hV : IsEmpty V := ⟨fun v => by simpa using hLmem (v, 0)⟩
    have hn : n = 0 := by
      rw [← hcard]
      exact Fintype.card_eq_zero
    subst hn
    exact ⟨Equiv.equivOfIsEmpty V (Fin 0), by simp [tourValue, cycleCost]⟩
  | cons x₀ L' =>
    obtain ⟨K, hK⟩ : ∃ K : List (V × Fin 2), K = L'.filter fun x => x.2 = x₀.2 := ⟨_, rfl⟩
    have hmemK : ∀ x, x ∈ x₀ :: K ↔ x.2 = x₀.2 := by
      intro x
      rw [hK, List.mem_cons, List.mem_filter]
      constructor
      · rintro (h | h)
        · rw [h]
        · simpa using h.2
      · intro h
        rcases List.mem_cons.mp (hLmem x) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', by simpa using h⟩
    have hsub : (x₀ :: K).Sublist (x₀ :: L') := by
      rw [hK]
      exact List.Sublist.cons_cons x₀ List.filter_sublist
    have hKnd : ((x₀ :: K).map Prod.fst).Nodup := by
      refine List.Nodup.map_on ?_ (hLnd.sublist hsub)
      intro x hx y hy hxy
      exact Prod.ext hxy (((hmemK x).mp hx).trans ((hmemK y).mp hy).symm)
    have hKmem : ∀ v, v ∈ (x₀ :: K).map Prod.fst := fun v =>
      List.mem_map.mpr ⟨(v, x₀.2), (hmemK _).mpr rfl, rfl⟩
    have hlen : ((x₀ :: K).map Prod.fst).length = n := by
      rw [length_eq_card _ hKnd hKmem, hcard]
    obtain ⟨σ, hσ⟩ := exists_equiv_of_list _ hKnd hKmem hlen
    refine ⟨σ, ?_⟩
    rw [tourValue_eq_cycleCost, hσ, List.map_cons, List.map_cons, cycleCost, cycleCost, hK]
    exact walk_sublist hd (List.filter_sublist.map Prod.fst) _ _

end Lemmata.MatchingSymmetricSDP.Tour
