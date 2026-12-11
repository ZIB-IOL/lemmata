module

public import Lemmata.SpanningTreeXcLowerBound.MinorStatement
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# A spanning clique-minor model in the two-layer crossbar

The `false` layer consists of horizontal paths, and the `true` layer consists of
vertical paths. A rung joins the two vertices in each cell. Branch set `i` is the
union of row `i` in the first layer and column `i` in the second layer; its two
paths meet at the diagonal rung. The rung in cell `(i,j)` joins branch sets `i`
and `j`.
-/

namespace Lemmata.SpanningTreeXcLowerBound

/-- A cell of the `k × k` grid together with its layer. -/
def CrossbarVertex (k : ℕ) := Fin k × Fin k × Bool

instance (k : ℕ) : Fintype (CrossbarVertex k) :=
  instFintypeProd _ _

/-- Horizontal path edges in the `false` layer, vertical path edges in the `true`
layer, and a rung between the layers at every cell. -/
def crossbar (k : ℕ) : SimpleGraph (CrossbarVertex k) where
  Adj u v :=
    (u.2.2 = false ∧ v.2.2 = false ∧ u.1 = v.1 ∧
      (SimpleGraph.pathGraph k).Adj u.2.1 v.2.1) ∨
    (u.2.2 = true ∧ v.2.2 = true ∧ u.2.1 = v.2.1 ∧
      (SimpleGraph.pathGraph k).Adj u.1 v.1) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, hij, hpath⟩ | ⟨hu, hv, hij, hpath⟩ | ⟨hi, hj, hb⟩
    · exact Or.inl ⟨hv, hu, hij.symm, hpath.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, hij.symm, hpath.symm⟩)
    · exact Or.inr (Or.inr ⟨hi.symm, hj.symm, hb.symm⟩)⟩
  loopless := ⟨by intro v; simp⟩

@[simp]
theorem crossbar_adj_row {k : ℕ} (i j i' j' : Fin k) :
    (crossbar k).Adj (i, j, false) (i', j', false) ↔
      i = i' ∧ (SimpleGraph.pathGraph k).Adj j j' := by
  simp [crossbar]

@[simp]
theorem crossbar_adj_column {k : ℕ} (i j i' j' : Fin k) :
    (crossbar k).Adj (i, j, true) (i', j', true) ↔
      j = j' ∧ (SimpleGraph.pathGraph k).Adj i i' := by
  simp [crossbar]

@[simp]
theorem crossbar_adj_rung {k : ℕ} (i j i' j' : Fin k) :
    (crossbar k).Adj (i, j, false) (i', j', true) ↔ i = i' ∧ j = j' := by
  simp [crossbar]

/-- Assign a row-layer vertex to its row and a column-layer vertex to its column. -/
def crossbarVertexMap {k : ℕ} (v : CrossbarVertex k) : Fin k :=
  if v.2.2 then v.2.1 else v.1

@[simp]
theorem crossbarVertexMap_row {k : ℕ} (i j : Fin k) :
    crossbarVertexMap (i, j, false) = i := rfl

@[simp]
theorem crossbarVertexMap_column {k : ℕ} (i j : Fin k) :
    crossbarVertexMap (i, j, true) = j := rfl

/-- Each fiber is a row path joined to a column path by the diagonal rung.
No positivity assumption on `k` is needed: the index `i : Fin k` supplies the
vertices used to witness nonemptiness. -/
theorem crossbar_fiber_connected (k : ℕ) (i : Fin k) :
    ((crossbar k).induce {v | crossbarVertexMap v = i}).Connected := by
  let row : SimpleGraph.pathGraph k →g
      (crossbar k).induce {v | crossbarVertexMap v = i} :=
    { toFun := fun j => ⟨(i, j, false), rfl⟩
      map_rel' := by
        intro a b hab
        exact Or.inl ⟨rfl, rfl, rfl, hab⟩ }
  let column : SimpleGraph.pathGraph k →g
      (crossbar k).induce {v | crossbarVertexMap v = i} :=
    { toFun := fun j => ⟨(j, i, true), rfl⟩
      map_rel' := by
        intro a b hab
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hab⟩) }
  have diagonal : ((crossbar k).induce {v | crossbarVertexMap v = i}).Adj
      (row i) (column i) :=
    Or.inr (Or.inr ⟨rfl, rfl, Bool.false_ne_true⟩)
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨row i, ?_⟩
  rintro ⟨⟨a, b, layer⟩, h⟩
  cases layer with
  | false =>
      change a = i at h
      subst a
      exact (SimpleGraph.preconnected_pathGraph k i b).map row
  | true =>
      change b = i at h
      subst b
      exact diagonal.reachable.trans ((SimpleGraph.preconnected_pathGraph k i a).map column)

/-- An explicit spanning model of `K_k` in the two-layer crossbar.
The edge from branch set `i` to branch set `j` is represented by the rung at `(i,j)`. -/
noncomputable def crossbarModel (k : ℕ) :
    SpanningMinorModel (crossbar k) (⊤ : SimpleGraph (Fin k)) where
  vertexMap := crossbarVertexMap
  fiber_connected := crossbar_fiber_connected k
  edge_exists := by
    intro i j _
    exact ⟨(i, j, false), (i, j, true), rfl, rfl,
      Or.inr (Or.inr ⟨rfl, rfl, Bool.false_ne_true⟩)⟩

/-- The two-layer `k × k` crossbar has `2k²` vertices. -/
@[simp]
theorem card_crossbarVertex (k : ℕ) : Fintype.card (CrossbarVertex k) = 2 * k ^ 2 := by
  simp [CrossbarVertex, pow_two, Nat.mul_comm, Nat.mul_assoc]

instance crossbarAdjDecidable (k : ℕ) : DecidableRel (crossbar k).Adj := by
  intro u v
  dsimp only [crossbar]
  simp only [SimpleGraph.pathGraph_adj]
  infer_instance

/-- Every vertex of the two-layer crossbar has at most three neighbors. -/
theorem crossbar_degree_le_three (k : ℕ) (v : CrossbarVertex k) :
    (crossbar k).degree v ≤ 3 := by
  -- A path edge changes the coordinate sum by ±1, and a rung leaves it unchanged.
  let f : (crossbar k).neighborSet v → Fin 3 := fun w =>
    ⟨w.val.1.val + w.val.2.1.val + 1 - (v.1.val + v.2.1.val), by
      have hw : (crossbar k).Adj v w.val := w.property
      simp only [crossbar, SimpleGraph.pathGraph_adj, Fin.ext_iff] at hw
      omega⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨i₁, j₁, b₁⟩, h₁⟩ ⟨⟨i₂, j₂, b₂⟩, h₂⟩ h
    have heq := congrArg Fin.val h
    change (crossbar k).Adj v (i₁, j₁, b₁) at h₁
    change (crossbar k).Adj v (i₂, j₂, b₂) at h₂
    apply Subtype.ext
    change (i₁, j₁, b₁) = (i₂, j₂, b₂)
    rcases v with ⟨i, j, b⟩
    change i₁.val + j₁.val + 1 - (i.val + j.val) =
      i₂.val + j₂.val + 1 - (i.val + j.val) at heq
    cases b <;> cases b₁ <;> cases b₂ <;>
      simp [crossbar, SimpleGraph.pathGraph_adj, Fin.ext_iff] at h₁ h₂ ⊢ <;> omega
  simpa only [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- The maximum degree of the two-layer crossbar is at most three, also for `k = 0`. -/
theorem crossbar_maxDegree_le_three (k : ℕ) : (crossbar k).maxDegree ≤ 3 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le (crossbar k) 3 (crossbar_degree_le_three k)

end Lemmata.SpanningTreeXcLowerBound
