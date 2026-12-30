module

public import Lemmata.MatmulRank23.Ternary.BlockNineteen
public import Lemmata.MatmulRank23.Ternary.SevenBounds
public import Lemmata.MatmulRank23.Ternary.WeightNine

/-!
# The first length bound
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {P : Lines F₃} {s : Set I}

/-- It suffices to bound the weights in one slot, since the argument is cyclic. -/
theorem Uniform.of_first {k : ℕ}
    (h : ∀ ⦃d e f : I → M F₃⦄, Formula d e f → Heavy d k) : Uniform I k :=
  fun _ _ _ hf => ⟨hf,h hf,h hf.cycle,h hf.cycle.cycle⟩

/-- The small weights can be excluded in increasing order. The uniformity
hypotheses allow replacing any list of terms by another of the same length. -/
theorem Formula.impossible_of_weight_bounds (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (bounds : ∀ ⦃d e f : I → M F₃⦄, Formula d e f → ∀ ⦃X : M F₃⦄, X.rank = 1 →
      wt d X = 3 ∨ wt d X = 5 ∨ wt d X = 7 ∨ 9 ≤ wt d X)
    (three : ∀ ⦃d e f : I → M F₃⦄, Formula d e f → ¬ Attains d 3)
    (five : Uniform I 5 → ∀ ⦃d e f : I → M F₃⦄, Formula d e f → ¬ Attains d 5)
    (seven : Uniform I 7 → ∀ ⦃d e f : I → M F₃⦄, Formula d e f → ¬ Attains d 7) :
    False := by
  have from_five {d e f : I → M F₃} (h : Formula d e f) {X : M F₃} (hx : X.rank = 1) :=
    (bounds h hx).resolve_left (fun hw => three h ⟨X,hx,hw⟩)
  have h₅ : Uniform I 5 := Uniform.of_first fun _ _ _ h X hx => by
    have := from_five h hx
    omega
  have from_seven {d e f : I → M F₃} (h : Formula d e f) {X : M F₃} (hx : X.rank = 1) :=
    (from_five h hx).resolve_left (fun hw => five h₅ h ⟨X,hx,hw⟩)
  have h₇ : Uniform I 7 := Uniform.of_first fun _ _ _ h X hx => by
    have := from_seven h hx
    omega
  have h₉ : Uniform I 9 := Uniform.of_first fun _ _ _ h X hx =>
    (from_seven h hx).resolve_left (fun hw => seven h₇ h ⟨X,hx,hw⟩)
  exact High.no_nine hn (h₉ hf)

/-- With at most 21 positions the opposite block would be too short at
weights three and seven. The block hyperplane argument excludes five. -/
theorem Near.twenty_two (h : Formula a b c) : 22 ≤ Fintype.card I := by
  by_contra! hsmall
  have hn : Fintype.card I ≤ 21 := by omega
  have he : Fintype.card I ≤ 22 := by omega
  refine h.impossible_of_weight_bounds he ?_ ?_ (fun _ _ _ _ hf => hf.cycle.no_five hn) ?_
  · intro d e f hf X hx
    have := hf.short_dyad hn hx
    omega
  · exact fun _ _ _ hf => hf.no_three_short hn
  · rintro hu d e f hf ⟨X,hx,hw⟩
    have := hf.short_dyad hn hx
    have := dim_perp_hull e (seen d X)
    have := hu.four15 hf.cycle he (plane_normal ((rPart_dim X).trans hx))
      (perp_hull_le_cols (hf.gives (Set.Subset.refl _)).right_space)
      (by omega) (perp_scope _ _)
    have := ncard_parts (seen d X)
    unfold wt at hw
    omega

end

end Lemmata.MatmulRank23.Ternary
