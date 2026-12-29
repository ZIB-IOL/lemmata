module

public import Lemmata.SparseEquilibria.LiftRows

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The polytope as a slice of the simplex (`eq:slice`)

"For every inequality of `S` add a letter whose probability is a common inverse-polynomial
multiple of its slack … and a last letter for the remaining mass. … Write `E ⊆ ℝ^d` for the
linear span of the image under `p` of the affine hull of `S`. Then `E ∩ Δ_d = p(S)`. Indeed `p` is
affine and all image vectors have mass one, so a vector of mass one in `E` is the image of an
affine combination of points of the affine hull, and if it is nonnegative the slack letters show
that this combination satisfies every inequality of `S`."

Generic in a finite row system `rs : List (SRow V)`:

* `mem_of_mem_span`: if a linear functional `m` is `1` on an affine subspace `Q`, every `v` in the
  linear span of `Q` with `m v = 1` lies in `Q`;
* `eqSet rs`: the affine subspace cut out by the equation rows (it contains the affine hull of
  `S`; with a strict point the two agree, but only the inclusion is used);
* `LetterMap rs Λ`: an affine map `p : ℝ^V → ℝ^Λ` of mass one with, for every inequality row `j`,
  a letter equal to `γ · (rhs_j − row_j(z))`, `γ > 0`;
* `sliceE`: `E = span p(eqSet rs)`;
* **`slice_eq`** (`eq:slice`): if `p ≥ 0` on `S = {z : every row holds}`, then
  `{v ∈ E : v ≥ 0, Σ v = 1} = p(S)`; `slice_mem` is the nontrivial inclusion.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange

/-! ### Mass-one vectors in the span of an affine subspace -/

section MassSpan
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- If `m = 1` on `Q`, the mass-one part of `span Q` is `Q`. -/
lemma mem_of_mem_span (Q : AffineSubspace ℝ W) (m : W →ₗ[ℝ] ℝ) (hm : ∀ q ∈ Q, m q = 1) {v : W}
    (hv : v ∈ Submodule.span ℝ (Q : Set W)) (h1 : m v = 1) : v ∈ Q := by
  rcases (Q : Set W).eq_empty_or_nonempty with he | ⟨q0, hq0⟩
  · rw [he, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv, map_zero] at h1
    exact absurd h1 zero_ne_one
  have key : ∀ w ∈ Submodule.span ℝ (Q : Set W), w - m w • q0 ∈ Q.direction := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem q hq =>
      rw [hm q hq, one_smul, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hq hq0
    | zero => simp
    | add x y _ _ hx hy =>
      have := Q.direction.add_mem hx hy
      rw [map_add, add_smul]
      convert this using 1
      abel
    | smul c x _ hx =>
      have := Q.direction.smul_mem c hx
      rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub]
      exact this
  have := key v hv
  rw [h1, one_smul, ← vsub_eq_sub] at this
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem hq0 v).mp this

end MassSpan

/-! ### Rows: linearity of `tval` and the equation subspace -/

section Rows
variable {V : Type*}

lemma tval_add (l : List (V × ℝ)) (x y : V → ℝ) : tval l (x + y) = tval l x + tval l y := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [tval_cons, ih, Pi.add_apply]; ring

lemma tval_smul (l : List (V × ℝ)) (c : ℝ) (x : V → ℝ) : tval l (c • x) = c * tval l x := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [tval_cons, ih, Pi.smul_apply, smul_eq_mul]; ring

lemma tval_sub (l : List (V × ℝ)) (x y : V → ℝ) : tval l (x - y) = tval l x - tval l y := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [tval_cons, ih, Pi.sub_apply]; ring

/-- The affine subspace of the equation rows. -/
def eqSet (rs : List (SRow V)) : AffineSubspace ℝ (V → ℝ) where
  carrier := {z | ∀ r ∈ rs, r.eq = true → tval r.terms z = r.rhs}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    intro r hr he
    simp only [vsub_eq_sub, vadd_eq_add, tval_add, tval_smul, tval_sub, h₁ r hr he, h₂ r hr he,
      h₃ r hr he]
    ring

lemma mem_eqSet {rs : List (SRow V)} {z : V → ℝ} :
    z ∈ eqSet rs ↔ ∀ r ∈ rs, r.eq = true → tval r.terms z = r.rhs := Iff.rfl

/-- The points of the row system. -/
def SatAll (rs : List (SRow V)) (z : V → ℝ) : Prop := ∀ r ∈ rs, r.Sat z

lemma satAll_eqSet {rs : List (SRow V)} {z : V → ℝ} (h : SatAll rs z) : z ∈ eqSet rs := by
  intro r hr he
  have := h r hr
  simpa [SRow.Sat, he] using this

/-- The inequality rows. -/
abbrev Ineq (rs : List (SRow V)) := {j : Fin rs.length // (rs.get j).eq = false}

/-- An affine letter map of mass one with one slack letter per inequality row. -/
structure LetterMap (rs : List (SRow V)) (Λ : Type*) [Fintype Λ] where
  p : (V → ℝ) →ᵃ[ℝ] (Λ → ℝ)
  mass : ∀ z, ∑ l, p z l = 1
  slack : Ineq rs → Λ
  γ : ℝ
  γ_pos : 0 < γ
  slack_eq : ∀ j z, p z (slack j) = γ * ((rs.get j.1).rhs - tval (rs.get j.1).terms z)

variable {rs : List (SRow V)} {Λ : Type*} [Fintype Λ] (P : LetterMap rs Λ)

/-- `E = span p(eqSet)`. -/
def LetterMap.sliceE : Submodule ℝ (Λ → ℝ) :=
  Submodule.span ℝ (P.p '' (eqSet rs : Set (V → ℝ)))

/-- The total mass as a linear functional. -/
def massL : (Λ → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ l, v l
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_sum]

/-- **The slice, nontrivial inclusion**: a nonnegative mass-one vector of `E` is `p(z)` for a
point `z` of the row system. -/
theorem LetterMap.slice_mem {v : Λ → ℝ} (hv : v ∈ P.sliceE) (h0 : ∀ l, 0 ≤ v l)
    (h1 : ∑ l, v l = 1) : ∃ z, SatAll rs z ∧ P.p z = v := by
  have hQ : v ∈ (eqSet rs).map P.p := by
    refine mem_of_mem_span _ massL (fun q hq => ?_) ?_ h1
    · obtain ⟨z, _, rfl⟩ := (AffineSubspace.mem_map).mp hq
      exact P.mass z
    · rw [AffineSubspace.coe_map]; exact hv
  obtain ⟨z, hz, rfl⟩ := (AffineSubspace.mem_map).mp hQ
  refine ⟨z, fun r hr => ?_, rfl⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
  cases he : (rs.get j).eq
  · have := h0 (P.slack ⟨j, he⟩)
    rw [P.slack_eq] at this
    have hγ := P.γ_pos
    simp only [SRow.Sat, he, Bool.false_eq_true, ite_false]
    nlinarith
  · simp only [SRow.Sat, he, ite_true]
    exact hz _ (List.get_mem _ _) he

/-- **`eq:slice`**: `E ∩ Δ = p(S)` when `p(S) ⊆ ℝ^Λ_{≥0}`. -/
theorem LetterMap.slice_eq (hnn : ∀ z, SatAll rs z → ∀ l, 0 ≤ P.p z l) :
    {v | v ∈ P.sliceE ∧ (∀ l, 0 ≤ v l) ∧ ∑ l, v l = 1} = P.p '' {z | SatAll rs z} := by
  ext v
  constructor
  · rintro ⟨hv, h0, h1⟩
    obtain ⟨z, hz, rfl⟩ := P.slice_mem hv h0 h1
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Submodule.subset_span ⟨z, satAll_eqSet hz, rfl⟩, hnn z hz, P.mass z⟩

end Rows

end Lemmata.SparseEquilibria.Exchange
