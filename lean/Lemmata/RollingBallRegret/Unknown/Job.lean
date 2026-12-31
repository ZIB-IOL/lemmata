module

public import Lemmata.RollingBallRegret.Unknown.Face
public import Lemmata.RollingBallRegret.Unknown.Freeze
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic

/-! The two calls of a pair use one pre-pair residual. A row is evaluated
on reply arrays with harmless padding outside the job. Query values are independent of padding and of
the first reply of their own pair. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Unknown
open Grid
variable {n m T : ℕ} {U : Units T m} {G : Grid U}

/-- Fixed public parameters. v₀ also breaks direction ties at zero. -/
structure ListRule (G : Grid U) (n : ℕ) where
  D : ℝ
  b : ℝ
  v₀ : Space n
  unit : ‖v₀‖ = 1

namespace ListRule
variable (A : ListRule G n)

/-- Initial aggregate, previous target, incoming active cores. -/
abbrev Source (n : ℕ) := Space n × Space n × (ℕ → Space n)
/-- Origin, source, destination target, actual replies in call order. -/
abbrev Row (n : ℕ) := Space n × Source n × Space n × (ℕ → Space n)
/-- Actual reply and outward direction. -/
abbrev Entry (n : ℕ) := Space n × Space n

noncomputable def core (o : Space n) (e : Entry n) :=
  localPoint A.D A.b o (e.1 - A.b • e.2)

noncomputable def full (o : Space n) (e : Entry n) : Space n × Space n :=
  (e.1, A.core o e + U.a • e.2)

noncomputable def direction (x : Space n) :=
  if x = 0 then A.v₀ else unitDirection x

theorem unit_direction (x : Space n) : ‖A.direction x‖ = 1 := by
  unfold direction
  split
  · exact A.unit
  · exact norm_unitDirection (by assumption)

theorem residual (x : Space n) : x = ‖x‖ • A.direction x := by
  unfold direction
  split
  · simp [*]
  · rename_i h
    simp [unitDirection, smul_smul, h]

variable (G) in
noncomputable def step (i : ℕ) (r : Row n) :=
  (2 * G.weight i / mass i) • (r.2.2.1 - r.2.1.2.1)

variable (G) in
noncomputable def target (i : ℕ) (r : Row n) (k : ℕ) :=
  r.2.1.2.1 + (k : ℝ) • step G i r

theorem target_end (i : ℕ) (r : Row n) : target G i r (G.pairs i) = r.2.2.1 := by
  rw [target, step, smul_smul, ← mul_div_assoc, G.pair_mass, div_self (mass_pos _).ne', one_smul]
  abel

noncomputable def axis (i : ℕ) (r : Row n) (k : ℕ) (y : Space n) :=
  A.direction (target G i r (k+1) - y)

noncomputable def ray (i : ℕ) (r : Row n) (k : ℕ) (y : Space n) (j : ℕ) :=
  A.direction (A.axis i r k y + G.coeff i • r.2.1.2.2 j)

noncomputable def raw (i : ℕ) (r : Row n) (k : ℕ) (y : Space n) (j : ℕ) : Entry n :=
  (r.2.2.2 j, A.ray i r k y j)

/-- Retain the larger norm, prioritizing the first call on a tie. -/
noncomputable def sort (o : Space n) (e f : Entry n) :=
  if ‖A.core o e‖ < ‖A.core o f‖ then (f,e) else (e,f)

noncomputable def pair (i : ℕ) (r : Row n) (k : ℕ) (y : Space n) :=
  A.sort r.1 (A.raw i r k y (2*k)) (A.raw i r k y (2*k+1))

noncomputable def move (i : ℕ) (r : Row n) (k : ℕ) (y : Space n) :=
  let p := A.pair i r k y
  y + G.weight i • ((A.core r.1 p.1 - r.2.1.2.2 (2*k)) +
    (A.core r.1 p.2 - r.2.1.2.2 (2*k+1)) + U.a • p.2.2)

noncomputable def progress (i : ℕ) (r : Row n) : ℕ → Space n
  | 0 => r.2.1.1
  | k+1 => A.move i r k (progress i r k)

noncomputable def result (i : ℕ) (r : Row n) (k : ℕ) :=
  A.pair i r k (A.progress i r k)

noncomputable def query (i : ℕ) (r : Row n) (j : ℕ) :=
  -A.ray i r (j/2) (A.progress i r (j/2)) j

/-- If the child has the same number of calls, duplicate each active
entry. Otherwise there is exactly one copy per child call. -/
def parentIndex (G : Grid U) (i j : ℕ) :=
  if G.calls i = G.calls (i+1) then j / 2 else j

noncomputable def child (i : ℕ) (r : Row n) : Source n :=
  (A.progress i r (G.pairs i), r.2.2.1,
    fun j => A.core r.1 (A.result i r (parentIndex G i j)).1)

theorem parentIndex_lt (i j : ℕ) (hj : j < G.calls (i+1)) :
    parentIndex G i j < G.pairs i := by
  have h := G.split i
  unfold parentIndex
  split <;> unfold Grid.calls at * <;> omega

theorem direction_query (i : ℕ) (r : Row n) (j : ℕ) : ‖A.query i r j‖ = 1 := by
  rw [query, norm_neg, ray]
  exact A.unit_direction _

theorem sort_spec (o : Space n) (e f : Entry n) :
    (A.sort o e f = (e,f) ∨ A.sort o e f = (f,e)) ∧
    ‖A.core o (A.sort o e f).2‖ ≤ ‖A.core o (A.sort o e f).1‖ := by
  by_cases h : ‖A.core o e‖ < ‖A.core o f‖
  · rw [sort, ite_eq_left h]
    exact ⟨Or.inr rfl, h.le⟩
  · rw [sort, ite_eq_right h]
    exact ⟨Or.inl rfl, le_of_not_gt h⟩

theorem result_cases (i : ℕ) (r : Row n) (k : ℕ) :
    let e := (r.2.2.2 (2*k), -A.query i r (2*k))
    let f := (r.2.2.2 (2*k+1), -A.query i r (2*k+1))
    (A.result i r k = (e,f) ∨ A.result i r k = (f,e)) ∧
    ‖A.core r.1 (A.result i r k).2‖ ≤ ‖A.core r.1 (A.result i r k).1‖ := by
  simp only [result, pair, raw, query, show 2*k/2 = k by omega,
    show (2*k+1)/2 = k by omega, neg_neg]
  exact A.sort_spec _ _ _

theorem progress_eq (i : ℕ) (o : Space n) (s : Source n) (q : Space n)
    {x y : ℕ → Space n} (k : ℕ) (h : ∀ j < 2*k, x j = y j) :
    A.progress i (o,s,q,x) k = A.progress i (o,s,q,y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [progress, progress, ih (fun j hj => h j (by omega))]
    simp only [move, pair, raw, ray, axis, target, step, h (2*k) (by omega), h (2*k+1) (by omega)]

theorem query_eq (i : ℕ) (o : Space n) (s : Source n) (q : Space n)
    {x y : ℕ → Space n} (j : ℕ) (h : ∀ l < j, x l = y l) :
    A.query i (o,s,q,x) j = A.query i (o,s,q,y) j := by
  rw [query, query, A.progress_eq i o s q (j/2) (fun l hl => h l (by omega))]
  rfl

end ListRule
end Lemmata.RollingBallRegret.Unknown
