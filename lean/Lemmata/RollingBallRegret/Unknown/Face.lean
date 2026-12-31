module

public import Lemmata.RollingBallRegret.Unknown.Inputs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic

/-! Measurable deterministic selection of the top supporting halfspace,
and the support gains of translated oracle replies. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Grid Refresh
open scoped RealInnerProductSpace
variable {n m T k : ℕ} {a o v x g : Space n} {D b l : ℝ} {C : Body a D b}
  {U : Units T m} {G : Grid U}

theorem local_gain (O : Oracle C) (f : Fits U D b) (ho : o ∈ C.core)
    (hx : x ∈ C.core) (hd : g + l • localPoint D b o x ≠ 0) :
    let v := unitDirection (g + l • localPoint D b o x)
    let y := O.answer (-v) - b • v
    y ∈ C.core ∧ 0 ≤ gain g l (localPoint D b o x) (localPoint D b o y) := by
  obtain ⟨hy,_,hs⟩ := local_support O f ho (norm_unitDirection hd)
  refine ⟨hy,?_⟩
  let d := g + l • localPoint D b o x
  have he : ‖d‖ • unitDirection d = d := by simp [d, unitDirection, smul_smul, hd]
  have h := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg d) (hs x hx)
  rw [← real_inner_smul_left, he, ← neg_sub, inner_neg_right] at h
  exact neg_nonpos.mp h

namespace Face
abbrev Pair (n : ℕ) := Space n × Space n

noncomputable def score (d : Space n) (p : Pair n) := ⟪p.1,d - p.2⟫

/-- Scan in order, updating only at strict improvement. The initial
candidate below will be the first call, also scanned at index zero. -/
noncomputable def best (d : Space n) (p : Pair n) : (k : ℕ) → (Fin k → Pair n) → Pair n
  | 0, _ => p
  | k + 1, x =>
    let y := best d p k (fun i => x i.castSucc)
    if score d y < score d (x (Fin.last k)) then x (Fin.last k) else y

theorem best_spec (d : Space n) (p : Pair n) (k : ℕ) (x : Fin k → Pair n) :
    (best d p k x = p ∨ ∃ i, best d p k x = x i) ∧
    score d p ≤ score d (best d p k x) ∧
    ∀ i, score d (x i) ≤ score d (best d p k x) := by
  induction k with
  | zero => simp [best]
  | succ k ih =>
    let y := best d p k (fun i => x i.castSucc)
    obtain ⟨hy,hp,hx⟩ := ih (fun i => x i.castSucc)
    have h : score d y ≤ score d (best d p (k + 1) x) ∧
        score d (x (Fin.last k)) ≤ score d (best d p (k + 1) x) := by
      rw [best]
      split
      · exact ⟨(by assumption : score d y < _).le, le_rfl⟩
      · exact ⟨le_rfl, le_of_not_gt (by assumption)⟩
    refine ⟨?_,hp.trans h.1,?_⟩
    · rw [best]
      split
      · exact Or.inr ⟨_,rfl⟩
      · rcases hy with he | ⟨i,he⟩
        · exact Or.inl he
        · exact Or.inr ⟨i.castSucc,he⟩
    · intro i
      exact Fin.lastCases h.2 (fun j => (hx j).trans h.1) i

theorem measurable_best {α : Type*} [MeasurableSpace α] {d : α → Space n} {p : α → Pair n}
    (hd : Measurable d) (hp : Measurable p) (x : α → Fin k → Pair n) (hx : Measurable x) :
    Measurable (fun u => best (d u) (p u) k (x u)) := by
  induction k with
  | zero => simpa [best] using hp
  | succ k ih =>
    have hy := ih (fun u i => x u i.castSucc) (by fun_prop)
    simp only [best]
    apply Measurable.ite _ (by fun_prop) hy
    apply measurableSet_lt
    · exact (hy.fst).inner (hd.sub hy.snd)
    · unfold score
      fun_prop

abbrev Queries (G : Grid U) (n : ℕ) := Fin (G.calls 0) → Inputs G n → Space n

/-- Decode the outward direction and the local core from an actual query
and its reply. -/
noncomputable def entry (D b : ℝ) (Q : Queries G n) (X : Inputs G n) (i : Fin (G.calls 0)) :
    Pair n :=
  (-Q i X, localPoint D b X.1 (X.2.2.2 0 i - b • (-Q i X)))

noncomputable def select (D b : ℝ) (Q : Queries G n) (X : Inputs G n) :=
  best (X.2.2.1 0 - X.2.1) (entry D b Q X ⟨0,G.calls_pos 0⟩) _ (entry D b Q X)

theorem measurable_select (D b : ℝ) {Q : Queries G n} (hQ : ∀ i, Measurable (Q i)) :
    Measurable (select D b Q) := by
  have he (i) : Measurable (fun X => entry D b Q X i) := by
    have := hQ i
    unfold entry localPoint
    fun_prop
  exact measurable_best (by fun_prop) (he _) _ (Measurable.of_eval he)

theorem chosen (D b : ℝ) (Q : Queries G n) (X : Inputs G n) :
    ∃ i, select D b Q X = entry D b Q X i := by
  rcases (best_spec (X.2.2.1 0 - X.2.1) (entry D b Q X ⟨0,G.calls_pos 0⟩) _
    (entry D b Q X)).1 with h | h
  · exact ⟨_,h⟩
  · exact h

theorem support (O : Oracle C) (f : Fits U D b) {Q : Queries G n} {X : Inputs G n}
    (ho : X.1 ∈ C.core) (hunit : ∀ i, ‖Q i X‖ = 1)
    (hr : ∀ i, X.2.2.2 0 i = O.answer (Q i X)) :
    ‖(select D b Q X).1‖ = 1 ∧ ∀ k ∈ C.core,
      ⟪(select D b Q X).1,localPoint D b X.1 k - (select D b Q X).2⟫ ≤ 0 := by
  obtain ⟨i,he⟩ := chosen D b Q X
  have hv : ‖-Q i X‖ = 1 := by rw [norm_neg, hunit]
  have hs := (local_support O f ho hv).2.2
  rw [neg_neg] at hs
  rw [he,entry]
  erw [hr i]
  exact ⟨hv, hs⟩

/-- At the top both perturbed queries equal -g. Fixed selection makes
both new cores identical, so their average gain is the score deduction. -/
theorem maximal (D b : ℝ) {Q : Queries G n} {X : Inputs G n} (i : Fin (G.calls 0))
    (hq : Q i X = -g) (l : ℝ) :
    let c := (entry D b Q X i).2
    ⟪g,X.2.2.1 0 - X.2.1⟫ - (gain g l 0 c + gain g l 0 c) / 2 ≤
      score (X.2.2.1 0 - X.2.1) (select D b Q X) := by
  apply le_trans _ ((best_spec _ _ _ (entry D b Q X)).2.2 i)
  simp only [score, entry, hq, neg_neg, gain, smul_zero, add_zero, sub_zero, inner_sub_right]
  linarith

end Face
end Lemmata.RollingBallRegret.Unknown
