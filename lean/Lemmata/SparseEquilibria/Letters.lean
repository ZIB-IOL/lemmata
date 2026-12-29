module

public import Lemmata.SparseEquilibria.Slice

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The letter map of a row system (`thm:finite`, "One alphabet", generic part)

"For `z ∈ S` define a letter distribution `p(z)` whose first blocks are [the visible letters]. …
For every inequality of `S` add a letter whose probability is a common inverse-polynomial multiple
of its slack, small enough that these probabilities sum to at most `1/4`, and a last letter for
the remaining mass."

Generic in a finite row system `rs : List (SRow V)` and affine visible letters
`a ↦ vis a z + vc a` (`Vis` finite):

* `tvalL l`: `tval l` as a linear functional; `affC f c = f + c` as an affine map;
* `Alph Vis rs = Vis ⊕ Ineq rs ⊕ Unit`: visible letters, one slack letter per inequality row,
  the last letter;
* **`mkLetter`**: the `LetterMap` with letters `vis a z + vc a`, `γ (rhs_j − row_j z)` and
  `1 − (the rest)` (`mkLetter_vis`, `mkLetter_slack`, `mkLetter_last`);
* `abs_tval_le`, `slack_sum_le`: on a point whose coordinates are bounded by `K`, the slacks of
  `S` sum to at most `rowWeight rs K = Σ_r (|rhs_r| + K Σ_t |c_t|)`;
* `slackγ rs K = 1/(4(|rowWeight rs K| + 1))`; **`slack_mass_le`**: then the slack letters have
  mass at most `1/4`;
* **`mkLetter_nonneg`**: if the visible letters are nonnegative with mass at most `3/8` on `S`
  and the coordinates of `S` are bounded by `K`, then with `γ = slackγ rs K` the letter law is
  nonnegative on `S`, and the last letter is at least `3/8` (`mkLetter_last_ge`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange

variable {V : Type*}

/-! ### Affine pieces -/

/-- `tval l` as a linear functional. -/
def tvalL (l : List (V × ℝ)) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun := tval l
  map_add' := tval_add l
  map_smul' c x := tval_smul l c x

@[simp] lemma tvalL_apply (l : List (V × ℝ)) (x : V → ℝ) : tvalL l x = tval l x := rfl

/-- `f + c` as an affine map. -/
def affC (f : (V → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : (V → ℝ) →ᵃ[ℝ] ℝ :=
  f.toAffineMap + AffineMap.const ℝ (V → ℝ) c

@[simp] lemma affC_apply (f : (V → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (z : V → ℝ) : affC f c z = f z + c := rfl

/-! ### The alphabet and the letter map -/

/-- Visible letters, one slack letter per inequality row, and the last letter. -/
abbrev Alph (Vis : Type*) (rs : List (SRow V)) := Vis ⊕ Ineq rs ⊕ Unit

variable {Vis : Type*} [Fintype Vis] (rs : List (SRow V))
  (vis : Vis → (V → ℝ) →ₗ[ℝ] ℝ) (vc : Vis → ℝ) (γ : ℝ)

/-- The slack of row `j` at `z`. -/
def slackOf (j : Ineq rs) (z : V → ℝ) : ℝ := (rs.get j.1).rhs - tval (rs.get j.1).terms z

/-- The coordinates of the letter map. -/
def letterAff : Alph Vis rs → (V → ℝ) →ᵃ[ℝ] ℝ
  | .inl a => affC (vis a) (vc a)
  | .inr (.inl j) => affC (-γ • tvalL (rs.get j.1).terms) (γ * (rs.get j.1).rhs)
  | .inr (.inr _) => affC (-(∑ a, vis a) + γ • ∑ j : Ineq rs, tvalL (rs.get j.1).terms)
      (1 - ∑ a, vc a - ∑ j : Ineq rs, γ * (rs.get j.1).rhs)

/-- **The letter map**: visible letters `vis a z + vc a`, slack letters `γ · slack_j(z)`, last
letter for the remaining mass. -/
def mkLetter (hγ : 0 < γ) : LetterMap rs (Alph Vis rs) where
  p := AffineMap.pi (letterAff rs vis vc γ)
  mass z := by
    simp only [AffineMap.pi_apply, Fintype.sum_sum_type, letterAff, affC_apply, Fintype.sum_unique,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      tvalL_apply, smul_eq_mul, sum_add_distrib, mul_sum, sum_neg_distrib]
    simp only [neg_mul, sum_neg_distrib]
    ring
  slack j := .inr (.inl j)
  γ := γ
  γ_pos := hγ
  slack_eq j z := by
    simp only [AffineMap.pi_apply, letterAff, affC_apply, LinearMap.smul_apply, tvalL_apply,
      smul_eq_mul]
    ring

variable {rs vis vc γ} (hγ : 0 < γ)

@[simp] lemma mkLetter_vis (z : V → ℝ) (a : Vis) :
    (mkLetter rs vis vc γ hγ).p z (.inl a) = vis a z + vc a := rfl

@[simp] lemma mkLetter_slack (z : V → ℝ) (j : Ineq rs) :
    (mkLetter rs vis vc γ hγ).p z (.inr (.inl j)) = γ * slackOf rs j z := by
  change affC _ _ z = _
  simp only [affC_apply, LinearMap.smul_apply, tvalL_apply, smul_eq_mul, slackOf]
  ring

lemma mkLetter_last (z : V → ℝ) (u : Unit) :
    (mkLetter rs vis vc γ hγ).p z (.inr (.inr u)) =
      1 - ∑ a, (vis a z + vc a) - ∑ j : Ineq rs, γ * slackOf rs j z := by
  change affC _ _ z = _
  simp only [affC_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, tvalL_apply, smul_eq_mul, slackOf, sum_add_distrib,
    mul_sub, sum_sub_distrib, mul_sum]
  ring

/-! ### The mass of the slack letters -/

/-- The weight `Σ_r (|rhs_r| + K Σ_t |c_t|)` of a row system. -/
def rowWeight (rs : List (SRow V)) (K : ℝ) : ℝ :=
  (rs.map fun r => |r.rhs| + K * (r.terms.map fun t => |t.2|).sum).sum

lemma abs_tval_le (l : List (V × ℝ)) {K : ℝ} {x : V → ℝ} (hx : ∀ v, |x v| ≤ K) :
    |tval l x| ≤ K * (l.map fun t => |t.2|).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [tval_cons, List.map_cons, List.sum_cons]
    calc |t.2 * x t.1 + tval l x| ≤ |t.2 * x t.1| + |tval l x| := abs_add_le _ _
      _ ≤ |t.2| * K + K * (l.map fun t => |t.2|).sum := by
        rw [abs_mul]; gcongr; exact hx _
      _ = _ := by ring

lemma slack_sum_le {K : ℝ} {z : V → ℝ} (hz : SatAll rs z) (hK : ∀ v, |z v| ≤ K) :
    ∑ j : Ineq rs, slackOf rs j z ≤ rowWeight rs K := by
  have hs0 : ∀ j : Ineq rs, 0 ≤ slackOf rs j z := fun j => by
    have := hz _ (List.get_mem rs j.1)
    simp only [SRow.Sat, j.2, Bool.false_eq_true, ite_false] at this
    unfold slackOf; linarith
  have hfull : ∀ j : Fin rs.length, |(rs.get j).rhs - tval (rs.get j).terms z| ≤
      |(rs.get j).rhs| + K * ((rs.get j).terms.map fun t => |t.2|).sum := fun j =>
    (abs_sub _ _).trans (by gcongr; exact abs_tval_le _ hK)
  calc ∑ j : Ineq rs, slackOf rs j z
      = ∑ j ∈ (univ : Finset (Ineq rs)).map (Function.Embedding.subtype _),
          |(rs.get j).rhs - tval (rs.get j).terms z| := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (hs0 j)).symm
    _ ≤ ∑ j : Fin rs.length, |(rs.get j).rhs - tval (rs.get j).terms z| :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ j : Fin rs.length, (|(rs.get j).rhs| + K * ((rs.get j).terms.map fun t => |t.2|).sum) :=
        Finset.sum_le_sum fun j _ => hfull j
    _ = rowWeight rs K := by
        unfold rowWeight
        exact Fin.sum_univ_fun_getElem rs (fun r => |r.rhs| + K * (r.terms.map fun t => |t.2|).sum)

/-- The slack multiplier `1/(4(|rowWeight rs K| + 1))`. -/
def slackγ (rs : List (SRow V)) (K : ℝ) : ℝ := 1 / (4 * (|rowWeight rs K| + 1))

lemma slackγ_pos (rs : List (SRow V)) (K : ℝ) : 0 < slackγ rs K := by
  unfold slackγ; positivity

/-- **The slack letters have mass at most `1/4`.** -/
theorem slack_mass_le {K : ℝ} {z : V → ℝ} (hz : SatAll rs z) (hK : ∀ v, |z v| ≤ K) :
    ∑ j : Ineq rs, slackγ rs K * slackOf rs j z ≤ 1 / 4 := by
  rw [← mul_sum]
  have h := slack_sum_le hz hK
  have hw : rowWeight rs K ≤ |rowWeight rs K| + 1 := by linarith [le_abs_self (rowWeight rs K)]
  have hpos : (0 : ℝ) < |rowWeight rs K| + 1 := by positivity
  unfold slackγ
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

variable (rs vis vc) in
/-- The visible letters are nonnegative with mass at most `3/8` on `S`. -/
structure VisOK (K : ℝ) : Prop where
  nonneg : ∀ z, SatAll rs z → ∀ a, 0 ≤ vis a z + vc a
  mass : ∀ z, SatAll rs z → ∑ a, (vis a z + vc a) ≤ 3 / 8
  coord : ∀ z, SatAll rs z → ∀ v, |z v| ≤ K

/-- **The last letter is at least `3/8` on `S`.** -/
theorem mkLetter_last_ge {K : ℝ} (h : VisOK rs vis vc K) {z : V → ℝ} (hz : SatAll rs z) (u : Unit) :
    3 / 8 ≤ (mkLetter rs vis vc (slackγ rs K) (slackγ_pos rs K)).p z (.inr (.inr u)) := by
  rw [mkLetter_last]
  linarith [h.mass z hz, slack_mass_le hz (h.coord z hz)]

/-- **The letter law is nonnegative on `S`**, so `slice_eq` applies. -/
theorem mkLetter_nonneg {K : ℝ} (h : VisOK rs vis vc K) :
    ∀ z, SatAll rs z → ∀ l, 0 ≤ (mkLetter rs vis vc (slackγ rs K) (slackγ_pos rs K)).p z l := by
  intro z hz l
  rcases l with a | j | u
  · exact h.nonneg z hz a
  · rw [mkLetter_slack]
    have := hz _ (List.get_mem rs j.1)
    simp only [SRow.Sat, j.2, Bool.false_eq_true, ite_false] at this
    have := slackγ_pos rs K
    unfold slackOf
    nlinarith
  · linarith [mkLetter_last_ge h hz u]

/-- **`eq:slice` for the letter map**: `E ∩ Δ = p(S)`. -/
theorem mkLetter_slice {K : ℝ} (h : VisOK rs vis vc K) :
    {v | v ∈ (mkLetter rs vis vc (slackγ rs K) (slackγ_pos rs K)).sliceE ∧ (∀ l, 0 ≤ v l) ∧
      ∑ l, v l = 1} = (mkLetter rs vis vc (slackγ rs K) (slackγ_pos rs K)).p '' {z | SatAll rs z} :=
  LetterMap.slice_eq _ (mkLetter_nonneg h)

end Lemmata.SparseEquilibria.Exchange
