module

public import Lemmata.SpanningTreeMinSplit.Trees
import all Lemmata.SpanningTreeMinSplit.Trees
public import Lemmata.SpanningTreeSymmetricEF.GraphSubsetBounds
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped BigOperators Classical
open SimpleGraph

/-- A family of vertices meeting every specified row. -/
def Hits {F V : Type*} (R : F → V → Prop) (C : Finset V) : Prop :=
  ∀ f, ∃ v ∈ C, R f v

/-- A fractional cover of the rows by nonnegative vertex weights. -/
noncomputable def FractionalCover {F V : Type*} [Fintype V] (R : F → V → Prop)
    (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ f, 1 ≤ ∑ v, if R f v then w v else 0

/-- Pairwise incompatible rows give a lower bound for the fractional covering LP. -/
theorem fractional_packing {F V : Type*} [Fintype F] [Fintype V] {R : F → V → Prop}
    (unique : ∀ f g v, R f v → R g v → f = g) {w : V → ℝ} (hw : FractionalCover R w) :
    (Fintype.card F : ℝ) ≤ ∑ v, w v := by
  classical
  calc
    (Fintype.card F : ℝ) = ∑ _ : F, (1 : ℝ) := by simp
    _ ≤ ∑ f : F, ∑ v, if R f v then w v else 0 := Finset.sum_le_sum fun f _ => hw.2 f
    _ = ∑ v, ∑ f : F, if R f v then w v else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      by_cases h : ∃ f, R f v
      · obtain ⟨f, hf⟩ := h
        rw [Finset.sum_eq_single f]
        · simp [hf]
        · intro g _ hgf
          simp [show ¬ R g v from fun hg => hgf (unique g f v hg hf)]
        · simp
      · simp only [not_exists] at h
        simpa [h] using hw.1 v

/-- The integral version counts different representatives. -/
theorem integral_packing {F V : Type*} [Fintype F] {R : F → V → Prop}
    (unique : ∀ f g v, R f v → R g v → f = g) {C : Finset V} (hc : Hits R C) :
    Fintype.card F ≤ C.card := by
  classical
  choose v hv hR using hc
  have inj : Function.Injective (fun f => (⟨v f, hv f⟩ : C)) := by
    intro f g he
    have he' : v f = v g := congrArg Subtype.val he
    exact unique f g (v f) (hR f) (he' ▸ hR g)
  simpa using Fintype.card_le_of_injective _ inj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of a tree or graph whose two endpoints lie in the shore. -/
noncomputable def internal (T : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  T.edgeFinset ∩ S.sym2

/-- Equality in the spanning-tree subtour inequality, expressed in edge cardinalities. -/
noncomputable def Tight (T : SimpleGraph V) (S : Finset V) : Prop :=
  (internal T S).card + 1 = S.card

/-- This is precisely zero slack for the archive's labelled spanning-tree columns. -/
theorem tight_iff_zero_slack {n : ℕ} (T : SpanningTreeMinSplit.Tree n) (S : Finset (Fin n)) :
    Tight T.1 S ↔ SpanningTreeMinSplit.subtourSlack T S = 0 := by
  classical
  unfold Tight internal SpanningTreeMinSplit.subtourSlack SpanningTreeMinSplit.edgeValue
  rw [ExtendedFormulations.sum_graphIncidence_sym2]
  constructor
  · intro h
    have he : ((T.val.edgeFinset ∩ S.sym2).card : ℝ) + 1 = S.card := by exact_mod_cast h
    linarith
  · intro h
    have he : ((T.val.edgeFinset ∩ S.sym2).card : ℝ) + 1 = S.card := by linarith
    exact_mod_cast he

/-- The real-valued inequality at every actual tree column. -/
theorem tree_subtour_valid {T : SimpleGraph V} (hT : T.IsTree) {S : Finset V} (hs : S.Nonempty) :
    SpanningTreeSymmetricEF.Approximation.objective
      (SpanningTreeSymmetricEF.GraphSubsetBounds.subsetCost S)
      (ExtendedFormulations.graphIncidence T) ≤ (S.card : ℝ) - 1 :=
  SpanningTreeSymmetricEF.GraphSubsetBounds.tree_subset_objective hT S hs

/-- A cut certificate for the common induced shore, with witnesses on both sides. -/
def CutWitness (G : SimpleGraph V) (S U : Finset V) : Prop :=
  ∃ D : V → Prop, (∃ x ∈ S ∩ U, D x) ∧ (∃ x ∈ S ∩ U, ¬ D x) ∧
    ∀ x ∈ S ∩ U, ∀ y ∈ S ∩ U, G.Adj x y → (D x ↔ D y)

private theorem internal_mono (T : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    internal T A ⊆ internal T B := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    simp only [internal, Finset.mem_inter, Finset.mk_mem_sym2_iff] at he ⊢
    exact ⟨he.1, h he.2.1, h he.2.2⟩

private theorem internal_inter (T : SimpleGraph V) (S U : Finset V) :
    internal T (S ∩ U) = internal T S ∩ internal T U := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [internal, Finset.mem_inter, Finset.mk_mem_sym2_iff]
    tauto

/-- Two tight subtours on a single forest cannot have a separated nonempty intersection.
This version works directly on the actual edges, including when the host has extra edges. -/
theorem incompatible_of_cut {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsAcyclic)
    {S U : Finset V} (cut : CutWitness G S U) (hs : Tight T S) (hu : Tight T U) : False := by
  classical
  obtain ⟨D, ⟨x, hx, hDx⟩, ⟨y, hy, hDy⟩, hn⟩ := cut
  let I := S ∩ U
  let A := I.filter D
  let B := I.filter fun v => ¬ D v
  have hA : A.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,hDx⟩⟩
  have hB : B.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy,hDy⟩⟩
  have hpart : A.card + B.card = I.card := Finset.card_filter_add_card_filter_not ..
  have hsub : internal T I ⊆ internal T A ∪ internal T B := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      simp only [internal, Finset.mem_inter, Finset.mk_mem_sym2_iff,
        SimpleGraph.mem_edgeFinset] at he
      have eqv := hn u he.2.1 v he.2.2 (hTG he.1)
      simp only [internal, A, B, Finset.mem_union, Finset.mem_inter, Finset.mk_mem_sym2_iff,
        SimpleGraph.mem_edgeFinset, Finset.mem_filter]
      by_cases h : D u
      · exact Or.inl ⟨he.1, ⟨he.2.1,h⟩, he.2.2,eqv.mp h⟩
      · exact Or.inr ⟨he.1, ⟨he.2.1,h⟩, he.2.2,fun h' => h (eqv.mpr h')⟩
  have hab := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  have ha := ExtendedFormulations.acyclic_subset_card hT A hA
  have hb := ExtendedFormulations.acyclic_subset_card hT B hB
  have hc := ExtendedFormulations.acyclic_subset_card hT (S ∪ U)
    (Finset.union_nonempty.mpr (Or.inl ⟨x,(Finset.mem_inter.mp hx).1⟩))
  change (internal T A).card + 1 ≤ A.card at ha
  change (internal T B).card + 1 ≤ B.card at hb
  change (internal T (S ∪ U)).card + 1 ≤ (S ∪ U).card at hc
  have hSU : internal T S ∪ internal T U ⊆ internal T (S ∪ U) :=
    Finset.union_subset (internal_mono T Finset.subset_union_left)
      (internal_mono T Finset.subset_union_right)
  have hcount := Finset.card_union_add_card_inter (internal T S) (internal T U)
  rw [← internal_inter] at hcount
  have hvertex := Finset.card_union_add_card_inter S U
  have hle := Finset.card_le_card hSU
  change (internal T I).card ≤ _ at hab
  change (internal T S).card + 1 = S.card at hs
  change (internal T U).card + 1 = U.card at hu
  dsimp [I] at hab hpart
  omega

/-- The columns are precisely spanning trees of the host, on its full vertex set. -/
abbrev TreesOf (G : SimpleGraph V) := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

noncomputable instance (G : SimpleGraph V) : Fintype (TreesOf G) := Fintype.ofFinite _

end Lemmata.AprileFacetHitting
