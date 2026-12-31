module

public import Lemmata.RollingBallRegret.Unknown.SignSample
public import Lemmata.RollingBallRegret.Unknown.TagScale
public import Mathlib.Tactic

/-! A single public coordinate system for all assignments. The tags
occupy the same N⁵-dimensional subspace for every legal name. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree.Layout
open Finset Classical LowerUnits Signs
open scoped RealInnerProductSpace
variable {N T m : ℕ} {C η : ℝ} {U : LowerUnits T m C}

abbrev Index (N : ℕ) := Unit ⊕ Axis N ⊕ Fin (N ^ 5)
abbrev dim (N : ℕ) := Fintype.card (Index N)

theorem dimension (N : ℕ) : dim N = 1 + 2 * N ^ 5 := by
  simp only [dim, Index, Axis, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin]
  ring

def basis (i : Index N) : Space (dim N) :=
  EuclideanSpace.single (Fintype.equivFin _ i) 1

theorem orth (N : ℕ) : Orthonormal ℝ (@basis N) :=
  (EuclideanSpace.orthonormal_single (ι := Fin (dim N)) (𝕜 := ℝ)).comp _
    (Fintype.equivFin (Index N)).injective

def vertical (N : ℕ) := basis (N := N) (.inl ())
def signal (a : Axis N) := basis (N := N) (.inr (.inl a))
def shared (N : ℕ) (i : Fin (N ^ 5)) := basis (N := N) (.inr (.inr i))

theorem shared_orth (N : ℕ) : Orthonormal ℝ (shared N) :=
  (orth N).comp (fun i => .inr (.inr i)) (by intro i j h; simpa using h)

def plane (N : ℕ) := Submodule.span ℝ (Set.range (shared N))

theorem flat {v w : Space (dim N)} (h : ∀ i, ⟪v, shared N i⟫ = 0)
    (hw : w ∈ plane N) : ⟪v, w⟫ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]

abbrev assignments (U : LowerUnits T m C) (η : ℝ) :=
  coherent (Name U) (shared (slots T m)) η

def tag (j : ↥(assignments U η)) (x : Node (slots T m)) :=
  if h : x.Legal U then signVector (shared (slots T m)) (j.val ⟨x, h⟩) else 0

theorem legal_tag (j : ↥(assignments U η)) (b : Name U) :
    tag j b.val = signVector (shared (slots T m)) (j.val b) := by
  rw [tag, dite_eq_left b.property]

theorem tag_mem (j : ↥(assignments U η)) (x : Node (slots T m)) :
    tag j x ∈ plane (slots T m) := by
  unfold tag
  split
  · apply Submodule.smul_mem
    apply Submodule.sum_mem
    exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact Submodule.zero_mem _

def frame (acc : Accuracy U η) (j : ↥(assignments U η)) : Frame U (dim (slots T m)) η where
  e := vertical _
  signal := signal
  space := plane _
  tag := tag j
  unit := (orth _).norm_eq_one _
  signal_flat a := (orth _).inner_eq_zero (by simp)
  orth a b := by simp [signal, orthonormal_iff_ite.mp (orth _)]
  space_flat _ hw := flat (fun i => (orth _).inner_eq_zero (by simp)) hw
  transverse a _ hw := flat (fun i => (orth _).inner_eq_zero (by simp)) hw
  mem := tag_mem j
  norm x hx := by
    rw [legal_tag j ⟨x, hx⟩]
    exact signVector_unit (shared_orth _) (pow_pos (slots_pos U.ht U.hm) _) _
  coherent x hx y hy hne := by
    rw [legal_tag j ⟨x, hx⟩, legal_tag j ⟨y, hy⟩]
    exact coherent_pair j.property fun he => hne (congrArg Subtype.val he)
  accuracy := acc

theorem agree (acc : Accuracy U η) {j l : ↥(assignments U η)} {b : Name U}
    (h : ∀ a, a ≠ b → l.val a = j.val a) : (frame acc j).AgreeOff (frame acc l) b := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro x hx hne
  change tag l x = tag j x
  rw [legal_tag l ⟨x, hx⟩, legal_tag j ⟨x, hx⟩,
    h _ (fun he => hne (congrArg Subtype.val he))]

end Lemmata.RollingBallRegret.Unknown.Tree.Layout
