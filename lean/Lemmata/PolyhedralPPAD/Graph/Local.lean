module

public import Lemmata.PolyhedralPPAD.Field.Path

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Local graphs

Manuscript: `lem:graph` (Section 5), the form of its output.

A *local graph* has labels `(s, d)`: a stage `s : Fin L` and data bits `d : Pos → Bool`.
* Validity at stage `s` is the conjunction of a list of predicates, each on **three** data
  bits (`Pred3`).
* The successor and the predecessor at stage `s` are given by `Rule`s. A rule reads three
  addressed data bits and decides from them alone whether the neighbour exists and which
  bit to add modulo two at a fixed position. The stage moves to `s + 1` or `s − 1` (mod `L`).
  So the read count is `a_* = 3` for each direction.

`LocalGraph.Recip` collects the properties proved in `lem:graph`: reciprocity of the two
directions on valid labels and an explicit source. `LocalGraph.toGraph` turns this into the
abstract `Field.Graph` used by the field.
-/

namespace Lemmata.PolyhedralPPAD.LG

/-- A predicate on three data bits. -/
structure Pred3 (Pos : Type) where
  p : Fin 3 → Pos
  ok : (Fin 3 → Bool) → Bool

/-- A local rule: three addressed bits decide existence and the bit added at `pos`. -/
structure Rule (Pos : Type) where
  a : Fin 3 → Pos
  pos : Pos
  val : (Fin 3 → Bool) → Bool
  ex : (Fin 3 → Bool) → Bool

namespace Rule

variable {Pos : Type} [DecidableEq Pos]

/-- Apply a rule: add `val` at `pos` if the rule exists. -/
def apply (r : Rule Pos) (d : Pos → Bool) : Option (Pos → Bool) :=
  if r.ex (d ∘ r.a) then some (Function.update d r.pos (xor (d r.pos) (r.val (d ∘ r.a))))
  else none

end Rule

/-- A local graph. -/
structure LocalGraph where
  Pos : Type
  [fin : Fintype Pos]
  [dec : DecidableEq Pos]
  L : ℕ
  hL : 2 ≤ L
  preds : Fin L → List (Pred3 Pos)
  rs : Fin L → Rule Pos
  rp : Fin L → Rule Pos

attribute [instance] LocalGraph.fin LocalGraph.dec

namespace LocalGraph

variable (Γ : LocalGraph)

instance : NeZero Γ.L := ⟨by have := Γ.hL; omega⟩

/-- A label: a stage and data bits. -/
abbrev Label := Fin Γ.L × (Γ.Pos → Bool)

/-- Validity: all predicates of the stage hold. -/
def Valid (v : Γ.Label) : Prop := ∀ q ∈ Γ.preds v.1, q.ok (v.2 ∘ q.p) = true

instance (v : Γ.Label) : Decidable (Γ.Valid v) := by unfold Valid; infer_instance

/-- The successor. -/
def succ (v : Γ.Label) : Option Γ.Label := ((Γ.rs v.1).apply v.2).map fun d => (v.1 + 1, d)

/-- The predecessor. -/
def pred (v : Γ.Label) : Option Γ.Label := ((Γ.rp v.1).apply v.2).map fun d => (v.1 - 1, d)

/-- The conclusions of `lem:graph`: reciprocity on valid labels and an explicit source. -/
structure Recip (vs : Γ.Label) : Prop where
  succ_valid : ∀ v w, Γ.Valid v → Γ.succ v = some w → Γ.Valid w ∧ Γ.pred w = some v
  pred_valid : ∀ v w, Γ.Valid v → Γ.pred v = some w → Γ.Valid w ∧ Γ.succ w = some v
  vs_valid : Γ.Valid vs
  vs_src : Γ.pred vs = none
  vs_succ : (Γ.succ vs).isSome

variable {Γ}

lemma succ_stage {v w : Γ.Label} (h : Γ.succ v = some w) : w.1 = v.1 + 1 := by
  unfold succ at h
  cases ha : (Γ.rs v.1).apply v.2 with
  | none => rw [ha] at h; simp at h
  | some d => rw [ha] at h; simp at h; rw [← h]

lemma stage_succ_ne (s : Fin Γ.L) : s + 1 ≠ s := by
  intro h
  have h1 : (1 : Fin Γ.L) = 0 := by simpa using h
  have := Fin.one_eq_zero_iff.1 h1
  have := Γ.hL
  omega

/-- The abstract graph of a local graph with reciprocity. -/
noncomputable def toGraph {vs : Γ.Label} (H : Γ.Recip vs) : Field.Graph where
  Lb := {v : Γ.Label // Γ.Valid v}
  dec := inferInstance
  succ v := (Γ.succ v.1).pmap (fun w hw => ⟨w, hw⟩) fun w hw => (H.succ_valid v.1 w v.2 hw).1
  pred v := (Γ.pred v.1).pmap (fun w hw => ⟨w, hw⟩) fun w hw => (H.pred_valid v.1 w v.2 hw).1
  succ_iff v w := by
    constructor
    · intro h
      have h' : Γ.succ v.1 = some w.1 := by
        cases hs : Γ.succ v.1 with
        | none => simp [hs] at h
        | some x =>
          simp only [hs, Option.pmap_some, Option.some.injEq] at h
          rw [← h]
      have := (H.succ_valid v.1 w.1 v.2 h').2
      simp only [this, Option.pmap_some]
    · intro h
      have h' : Γ.pred w.1 = some v.1 := by
        cases hs : Γ.pred w.1 with
        | none => simp [hs] at h
        | some x =>
          simp only [hs, Option.pmap_some, Option.some.injEq] at h
          rw [← h]
      have := (H.pred_valid w.1 v.1 w.2 h').2
      simp only [this, Option.pmap_some]
  no_loop v h := by
    cases hs : Γ.succ v.1 with
    | none => simp [hs] at h
    | some x =>
      simp only [hs, Option.pmap_some, Option.some.injEq] at h
      have hx : x = v.1 := congrArg Subtype.val h
      have := succ_stage hs
      rw [hx] at this
      exact stage_succ_ne v.1.1 this.symm
  vs := ⟨vs, H.vs_valid⟩
  vs_src := by simp [H.vs_src]
  vs_succ := by
    rw [Option.isSome_pmap]; exact H.vs_succ

lemma toGraph_succ_none {vs : Γ.Label} (H : Γ.Recip vs) (v : (toGraph H).Lb) :
    (toGraph H).succ v = none ↔ Γ.succ v.1 = none := by
  exact Option.pmap_eq_none_iff

lemma toGraph_pred_none {vs : Γ.Label} (H : Γ.Recip vs) (v : (toGraph H).Lb) :
    (toGraph H).pred v = none ↔ Γ.pred v.1 = none := by
  exact Option.pmap_eq_none_iff

end LocalGraph

end Lemmata.PolyhedralPPAD.LG
