module

public import Lemmata.RollingBallRegret.Unknown.Lineage
public import Mathlib.Tactic

/-! A finite description of a name with shared subtrees. Each dependency
is stored once. The proof of uniqueness follows references in the first
tree, so it does not require indices to agree across different tables. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits
variable {N T m : ℕ} {C : ℝ} {U : LowerUnits T m C}

abbrev Name (U : LowerUnits T m C) := {x : Node (slots T m) // x.Legal U}

namespace Code

abbrev Line (N : ℕ) := Option (Copy N) × Guess N ×
  (Fin (4096 * N) → Option (Axis N ⊕ Copy N)) × Copy N
abbrev Book (N : ℕ) := Copy N × (Copy N → Option (Line N))

def pack (f : Node N → Copy N) (x : Node N) : Line N :=
  (x.parent.map f, x.guess, fun i => (x.steps.map (Sum.map id f))[i.val]?, x.copy)

def Represents (x : Node N) (b : Book N) :=
  ∃ f : Node N → Copy N, f x = b.1 ∧ ∀ y ∈ x.deps, b.2 (f y) = some (pack f y)

theorem exists_book (x : Name U) : ∃ b, Represents x.val b := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card x.val.deps ≤ Fintype.card (Copy (slots T m)) by
      simpa using x.property.limit)
  let f := Function.extend (@Subtype.val _ (· ∈ x.val.deps)) e (fun _ => 0)
  let B := Function.extend e (fun y => some (pack f y.val)) (fun _ => none)
  refine ⟨(f x.val, B), f, rfl, fun y hy => ?_⟩
  have he : f y = e ⟨y, hy⟩ := Subtype.val_injective.extend_apply e _ ⟨y, hy⟩
  change B (f y) = _
  rw [he]
  exact e.injective.extend_apply _ _ _

private theorem eq_lists {α β : Type} {f g : α → β} {l r : List α}
    (h : l.map f = r.map g) (he : ∀ a ∈ l, ∀ b ∈ r, f a = g b → a = b) : l = r := by
  induction l generalizing r with
  | nil => simpa using h.symm
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [he a (by simp) b (by simp) h.1, ih h.2
        (fun i hi j hj => he i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]

private theorem line_eq {x y : Node N} {f g : Node N → Copy N}
    (hx : x.steps.length ≤ 4096 * N) (hy : y.steps.length ≤ 4096 * N)
    (h : pack f x = pack g y)
    (ih : ∀ a ∈ x.refs, ∀ b ∈ y.refs, f a = g b → a = b) : x = y := by
  simp only [pack, Prod.mk.injEq] at h
  have hp : x.parent = y.parent := by
    have hh := h.1
    cases ha : x.parent <;> cases hb : y.parent <;> simp [ha, hb] at hh ⊢
    exact ih _ (Node.mem_refs.mpr (.inl ha)) _ (Node.mem_refs.mpr (.inl hb)) hh
  have hl : x.steps.map (Sum.map id f) = y.steps.map (Sum.map id g) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 4096 * N
    · exact congrFun h.2.2.1 ⟨i, hi⟩
    rw [List.getElem?_eq_none (by simpa using hx.trans (le_of_not_gt hi)),
      List.getElem?_eq_none (by simpa using hy.trans (le_of_not_gt hi))]
  have hz : x.steps = y.steps := by
    apply eq_lists hl
    rintro (a | a) ha (b | b) hb he <;> simp at he ⊢
    · exact he
    exact ih _ (Node.mem_refs.mpr (.inr ha)) _ (Node.mem_refs.mpr (.inr hb)) he
  cases x
  cases y
  exact congrArg₂ (fun p z => Node.mk p _ z _) hp hz |>.trans (by
    simp only [Node.mk.injEq]; exact ⟨rfl, h.2.1, rfl, h.2.2.2⟩)

private theorem unique_aux {f g : Node (slots T m) → Copy (slots T m)}
    {x y : Node (slots T m)} (hx : x.Legal U) (hy : y.Legal U)
    (h : ∀ a ∈ x.deps, ∀ b ∈ y.deps, f a = g b → pack f a = pack g b)
    (he : f x = g y) : x = y := by
  apply line_eq hx.length hy.length (h x x.self_mem y y.self_mem he)
  intro a ha b hb hab
  exact unique_aux (hx.dep (Node.of_ref ha)) (hy.dep (Node.of_ref hb))
    (fun i hi j hj => h i (Node.sub_of_ref ha hi) j (Node.sub_of_ref hb hj)) hab
termination_by sizeOf x
decreasing_by exact Node.smaller ha

def book (x : Name U) := (exists_book x).choose

theorem injective : Function.Injective (book (U := U)) := by
  intro x y he
  obtain ⟨f, hf, hx⟩ := (exists_book x).choose_spec
  obtain ⟨g, hg, hy⟩ := (exists_book y).choose_spec
  unfold book at he
  apply Subtype.ext
  apply unique_aux (f := f) (g := g) x.property y.property
  · intro a ha b hb hab
    apply Option.some.inj
    rw [← hx a ha, ← hy b hb, hab, he]
  exact hf.trans (by rw [he, hg])

end Code

instance (U : LowerUnits T m C) : Fintype (Name U) :=
  Fintype.ofInjective Code.book Code.injective

end Lemmata.RollingBallRegret.Unknown.Tree
