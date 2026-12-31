module

public import Lemmata.RollingBallRegret.Unknown.Signals
public import Mathlib.Tactic

/-! Content-addressed names for the correction tree. Multiplicity records
the integer number of grid steps. Only the canonical multiset listing is
used for legal records. The empty root is represented by none. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits

abbrev Axis (N : ℕ) := Fin N × Fin (N ^ 4)
abbrev Guess (N : ℕ) := Fin N → Fin (N ^ 4)
abbrev Copy (N : ℕ) := Fin (N + 1)

inductive Node (N : ℕ) where
  | mk (parent : Option (Node N)) (guess : Guess N)
      (steps : List (Axis N ⊕ Node N)) (copy : Copy N)

abbrev Coord (N : ℕ) := Axis N ⊕ Node N
abbrev Grid (N : ℕ) := Multiset (Coord N)

namespace Node
variable {N : ℕ}

def parent : Node N → Option (Node N) | .mk p _ _ _ => p
def guess : Node N → Guess N | .mk _ g _ _ => g
def steps : Node N → List (Coord N) | .mk _ _ z _ => z
def copy : Node N → Copy N | .mk _ _ _ c => c
def grid (x : Node N) : Grid N := x.steps
def make (p : Option (Node N)) (g : Guess N) (z : Grid N) (c : Copy N) :=
  Node.mk p g z.toList c

variable {p : Option (Node N)} {g : Guess N} {z : Grid N} {c : Copy N} {x y b : Node N}

@[simp] theorem make_parent : (make p g z c).parent = p := rfl
@[simp] theorem make_guess : (make p g z c).guess = g := rfl
@[simp] theorem make_copy : (make p g z c).copy = c := rfl
@[simp] theorem make_grid : (make p g z c).grid = z := Multiset.coe_toList z

def refs (x : Node N) : Finset (Node N) :=
  x.parent.toFinset ∪ (x.steps.filterMap Sum.getRight?).toFinset

theorem mem_refs : y ∈ x.refs ↔ x.parent = some y ∨ Sum.inr y ∈ x.grid := by
  simp only [refs, mem_union, Option.mem_toFinset, Option.mem_def, List.mem_toFinset,
    List.mem_filterMap, grid, Multiset.mem_coe]
  refine or_congr_right ⟨?_, fun h => ⟨.inr y, h, rfl⟩⟩
  rintro ⟨a | a, ha, he⟩
  · contradiction
  · cases he; exact ha

theorem smaller (h : y ∈ x.refs) : sizeOf y < sizeOf x := by
  cases x with
  | mk p g l c =>
    rcases mem_refs.mp h with h | h
    · change p = some y at h
      subst p
      simp only [Node.mk.sizeOf_spec, Option.some.sizeOf_spec]
      omega
    · have ht := List.sizeOf_lt_of_mem (show Sum.inr y ∈ l from h)
      simp only [Node.mk.sizeOf_spec, Sum.inr.sizeOf_spec] at *
      omega

def deps (x : Node N) : Finset (Node N) :=
  insert x (x.refs.attach.biUnion fun i => deps i.val)
termination_by sizeOf x
decreasing_by exact smaller i.property

theorem deps_eq (x : Node N) : x.deps = insert x (x.refs.biUnion deps) := by
  rw [deps, attach_biUnion]

theorem mem_deps : y ∈ x.deps ↔ y = x ∨ ∃ b ∈ x.refs, y ∈ b.deps := by
  rw [deps_eq, mem_insert, mem_biUnion]

@[simp] theorem self_mem (x : Node N) : x ∈ x.deps := mem_deps.mpr (.inl rfl)

theorem sub_of_ref (h : y ∈ x.refs) : y.deps ⊆ x.deps :=
  fun _ ha => mem_deps.mpr (.inr ⟨_, h, ha⟩)

theorem of_ref (h : y ∈ x.refs) : y ∈ x.deps := sub_of_ref h (self_mem _)

theorem size_le (h : y ∈ x.deps) : sizeOf y ≤ sizeOf x := by
  induction x using deps.induct with
  | case1 x ih =>
    rcases mem_deps.mp h with rfl | ⟨b, hb, hy⟩
    · exact le_rfl
    exact (ih ⟨b, hb⟩ hy).trans (smaller hb).le

theorem closed (h : y ∈ x.deps) : y.deps ⊆ x.deps := by
  induction x using deps.induct with
  | case1 x ih =>
    rcases mem_deps.mp h with rfl | ⟨b, hb, hy⟩
    · exact Subset.rfl
    exact Subset.trans (ih ⟨b, hb⟩ hy) (sub_of_ref hb)

theorem before (h : y ∈ x.refs) : y.deps ⊆ x.deps.erase x := by
  intro b hb
  exact mem_erase.mpr ⟨fun he => (size_le hb).not_gt (he.symm ▸ smaller h), sub_of_ref h hb⟩

def Closed (s : Finset (Node N)) : Prop := ∀ y ∈ s, y.deps ⊆ s

theorem closed_erase (x : Node N) : Closed (x.deps.erase x) := by
  intro y hy
  obtain ⟨hne, h⟩ := mem_erase.mp hy
  obtain ⟨b, hb, hy⟩ := (mem_deps.mp h).resolve_left hne
  exact Subset.trans (closed hy) (before hb)

theorem deps_subset {s : Finset (Node N)} (hs : Closed s) (h : x.refs ⊆ s) :
    x.deps ⊆ insert x s := by
  intro y hy
  rcases mem_deps.mp hy with rfl | ⟨b, hb, hy⟩
  · exact mem_insert_self ..
  exact mem_insert_of_mem (hs _ (h hb) hy)

theorem fresh (p : Option (Node N)) (g : Guess N) (z : Grid N)
    {s : Finset (Node N)} (hs : s.card ≤ N) : ∃ c, make p g z c ∉ s := by
  by_contra! h
  have hc := card_le_card (show univ.image (make p g z) ⊆ s from
    image_subset_iff.mpr fun i _ => h i)
  rw [card_image_of_injective _ (show Function.Injective (make p g z) from fun i j he => congrArg copy he), card_univ,
    Fintype.card_fin] at hc
  omega

end Node
end Lemmata.RollingBallRegret.Unknown.Tree
