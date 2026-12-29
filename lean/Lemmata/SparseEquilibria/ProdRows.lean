module

public import Lemmata.SparseEquilibria.Letters
public import Lemmata.SparseEquilibria.LiftBounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The product of two row systems and the strict rows of the lifted polytope

"Let `S` be their Cartesian product." "The strict point of `S` gives a letter law `p_*` with
minimum entry `β_* > 0`."

* `SRow.mapV f`: a row with renamed variables (`sat_mapV`: `(r.mapV f).Sat x ↔ r.Sat (x ∘ f)`);
* **`prodRows rs₁ rs₂`**: the rows of `rs₁` on `Sum.inl`, those of `rs₂` on `Sum.inr`, with the
  trivial rows `0 ≤ 0` dropped; **`satAll_prodRows`**: its points are the pairs of points;
* `StrictRows δ rs x`: every nontrivial inequality row has slack at least `δ` at `x`;
  `strictRows_prod`;
* **`StrictLift.rows`**: a strict point of the lifted polytope (`StrictLift … δ p`) has slack at
  least `δ` in every nontrivial inequality row of `liftRows` (the trivial rows are the cell
  conditions off the cell, whose slack is identically zero).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse

/-! ### Renaming and products -/

section Prod
variable {V W : Type*}

/-- A row with renamed variables. -/
def SRow.mapV (f : V → W) (r : SRow V) : SRow W := ⟨r.terms.map fun t => (f t.1, t.2), r.rhs, r.eq⟩

lemma tval_map (f : V → W) (l : List (V × ℝ)) (x : W → ℝ) :
    tval (l.map fun t => (f t.1, t.2)) x = tval l (x ∘ f) := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, tval_cons, ih, Function.comp]

lemma sat_mapV (f : V → W) (r : SRow V) (x : W → ℝ) : (r.mapV f).Sat x ↔ r.Sat (x ∘ f) := by
  simp only [SRow.Sat, SRow.mapV, tval_map]

lemma mapV_triv (f : V → W) : (trivRow : SRow V).mapV f = trivRow := rfl

/-- The rows of the product, trivial rows dropped. -/
def prodRows (rs₁ : List (SRow V)) (rs₂ : List (SRow W)) : List (SRow (V ⊕ W)) :=
  (rs₁.map (SRow.mapV Sum.inl) ++ rs₂.map (SRow.mapV Sum.inr)).filter fun r => decide (r ≠ trivRow)

lemma mem_prodRows {rs₁ : List (SRow V)} {rs₂ : List (SRow W)} {r : SRow (V ⊕ W)} :
    r ∈ prodRows rs₁ rs₂ ↔ ((∃ r₁ ∈ rs₁, r₁.mapV Sum.inl = r) ∨ ∃ r₂ ∈ rs₂, r₂.mapV Sum.inr = r) ∧
      r ≠ trivRow := by
  simp [prodRows, List.mem_filter, or_and_right]

/-- **The points of the product.** -/
theorem satAll_prodRows {rs₁ : List (SRow V)} {rs₂ : List (SRow W)} (z : V ⊕ W → ℝ) :
    SatAll (prodRows rs₁ rs₂) z ↔ SatAll rs₁ (z ∘ Sum.inl) ∧ SatAll rs₂ (z ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [← sat_mapV]
      by_cases ht : r.mapV (Sum.inl : V → V ⊕ W) = trivRow
      · rw [ht]; exact sat_trivRow _
      · exact h _ (mem_prodRows.mpr ⟨.inl ⟨r, hr, rfl⟩, ht⟩)
    · rw [← sat_mapV]
      by_cases ht : r.mapV (Sum.inr : W → V ⊕ W) = trivRow
      · rw [ht]; exact sat_trivRow _
      · exact h _ (mem_prodRows.mpr ⟨.inr ⟨r, hr, rfl⟩, ht⟩)
  · rintro ⟨h₁, h₂⟩ r hr
    obtain ⟨⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩, -⟩ := mem_prodRows.mp hr
    · exact (sat_mapV _ _ _).mpr (h₁ _ hr₁)
    · exact (sat_mapV _ _ _).mpr (h₂ _ hr₂)

/-- Every nontrivial inequality row has slack at least `δ` at `x`. -/
def StrictRows {V : Type*} (δ : ℝ) (rs : List (SRow V)) (x : V → ℝ) : Prop :=
  ∀ r ∈ rs, r.eq = false → r ≠ trivRow → tval r.terms x + δ ≤ r.rhs

lemma strictRows_prod {δ : ℝ} {rs₁ : List (SRow V)} {rs₂ : List (SRow W)} {x₁ : V → ℝ}
    {x₂ : W → ℝ} (h₁ : StrictRows δ rs₁ x₁) (h₂ : StrictRows δ rs₂ x₂) :
    StrictRows δ (prodRows rs₁ rs₂) (Sum.elim x₁ x₂) := by
  intro r hr he ht
  obtain ⟨⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩, -⟩ := mem_prodRows.mp hr
  · simp only [SRow.mapV, tval_map] at he ⊢
    exact h₁ r₁ hr₁ he fun e => ht (e ▸ mapV_triv _)
  · simp only [SRow.mapV, tval_map] at he ⊢
    exact h₂ r₂ hr₂ he fun e => ht (e ▸ mapV_triv _)

/-- At a strict point every slack letter of a nontrivial row is at least `δ`. -/
lemma StrictRows.slack_ge {δ : ℝ} {rs : List (SRow V)} {x : V → ℝ} (h : StrictRows δ rs x)
    (hnt : ∀ r ∈ rs, r ≠ trivRow) (j : Ineq rs) : δ ≤ slackOf rs j x := by
  have := h _ (List.get_mem rs j.1) j.2 (hnt _ (List.get_mem rs j.1))
  unfold slackOf; linarith

lemma prodRows_nontriv (rs₁ : List (SRow V)) (rs₂ : List (SRow W)) :
    ∀ r ∈ prodRows rs₁ rs₂, r ≠ trivRow := fun _ hr => (mem_prodRows.mp hr).2

end Prod

/-! ### The strict rows of the lifted polytope -/

section Strict
variable {n H m : ℕ} {R : Rows n m} {A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {ε : ℝ}
  {L : ScoreLines ε (dLow H) (Fintype.card (Table H) + 1)} {δ : ℝ} {p : Lift n H m}

/-- **A strict point has slack `δ` in every nontrivial inequality row of `liftRows`.** -/
theorem StrictLift.rows (hs : StrictLift R A L δ p) : StrictRows δ (liftRows R A L) (vec p) := by
  have triv : ∀ {c : Prop}, (trivRow : SRow (LVar n H m)) ≠ trivRow → c := fun h => absurd rfl h
  unfold StrictRows
  rw [forall_liftRows]
  refine ⟨fun x _ _ => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x _ _ => ?_,
    fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_,
    fun x h => ?_, fun x h => ?_, fun x => ?_, fun x => ?_, fun x h => ?_, fun x _ _ => ?_,
    fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · simp only [lawLowR, leRow, tval_cons, tval_nil, vec_law]
    linarith [hs.law_low x.1 x.2]
  all_goals try (simp [lawSumR, reachR, plusR, dualTR, dualHR, dSumR, eqRow] at h)
  · simp only [memR, leRow, tval_append, tval_sumT, tval_cons, tval_nil, vec_X, vec_av]
    linarith [hs.mem x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2]
  · simp only [tloR, leRow, tval_cons, tval_nil, vec_T, vec_av]
    linarith [hs.tlo x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2]
  · simp only [thiR, leRow, tval_cons, tval_nil, vec_T, vec_av]
    linarith [hs.thi x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2]
  · simp only [hboxR, leRow, tval_cons, tval_nil, vec_hh, vec_av]
    linarith [hs.hbox x.1 x.2.1 x.2.2.1 x.2.2.2]
  · simp only [mu0R, leRow, tval_cons, tval_nil, vec_mu0]
    linarith [hs.mu0_pos x.1 x.2.1 x.2.2.1 x.2.2.2]
  · simp only [muR, leRow, tval_cons, tval_nil, vec_mu]
    linarith [hs.mu_pos x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2]
  · unfold dLowR
    split_ifs with hc
    · intro _ _
      simp only [leRow, tval_append, tval_reachT, tval_cons, tval_nil, vec_dd]
      linarith [hs.d_low x.1 x.2.1 x.2.2 hc]
    · intro _ h; exact triv h
  · unfold dOffR
    split_ifs with hc
    · intro h; simp [eqRow] at h
    · intro _ h; exact triv h
  · have := (hs.gp_lines x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 true).1 x.2.2
    simp only [gpPlusR, leRow, tval_cons, tval_nil, vec_gp, vec_X, vec_T, vec_av]
    simp only [lineScaled] at this
    linarith
  · have := (hs.gp_lines x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 false).1 x.2.2
    simp only [gpMinusR, leRow, tval_cons, tval_nil, vec_gp, vec_X, vec_T, vec_av]
    simp only [lineScaled] at this
    linarith
  · rcases x with ⟨h, i, σ⟩
    have := hs.gp_lines h.1 h.2.1 h.2.2.1 h.2.2.2 i σ
    simp only [gpLowR, leRow, tval_cons, tval_nil, vec_gp, vec_av]
    cases σ <;>
      simp only [signLo, signLinesS, Bool.false_eq_true, ite_false, ite_true] at this ⊢ <;>
      linarith [this.2]
  · have := hs.gq_le x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2
    simp only [gqLeR, leRow, tval_cons, tval_nil, vec_gq, vec_X, vec_T, vec_av]
    simp only [lineScaled] at this
    linarith
  · simp only [gqGeR, leRow, tval_cons, tval_nil, vec_gq, vec_av]
    linarith [hs.gq_ge x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2]
  · unfold rrLeR
    split_ifs with hc
    · intro _ _
      have := hs.rr_le x.1.1 x.1.2.1 x.1.2.2 hc x.2
      simp only [leRow, tval_reachT, tval_cons, vec_dd, vec_rr]
      simp only [lineScaled] at this
      linarith
    · intro _ h; exact triv h
  · unfold rrGeR
    split_ifs with hc
    · intro _ _
      simp only [leRow, tval_append, tval_reachT, tval_cons, tval_nil, vec_rr]
      linarith [hs.rr_ge x.1 x.2.1 x.2.2 hc]
    · intro _ h; exact triv h
  · unfold rrOffR
    split_ifs with hc
    · intro h; simp [eqRow] at h
    · intro _ h; exact triv h

end Strict

end Lemmata.SparseEquilibria.Exchange
