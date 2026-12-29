module

public import Lemmata.SparseEquilibria.LiftSize
public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Constraint
public import Lemmata.PolyhedralPPAD.Basic.MembershipExists

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `thm:tables` for part `core:full` of `thm:core`

"We use part `core:full` of `thm:core`: a full-dimensional polytope `P ⊆ [0,1]^n` given by
explicit inequalities with a strict point of inverse-polynomial slack, a matching matrix `M`."

For a class (2) instance `A : FullInstance`:

* **`fullR A`**: the rows `fullRows A` (box rows and `±(∑_S x − 1) ≤ ζ`) as `Rows n m`,
  `m = 2n + 2|sets|` (`fullR_m`); **`fullR_poly`**: `(fullR A).poly = A.polytope`;
* `fullR_strict`: the supplied `x₀` has slack `ζ/4` in every row; `fullR_mass_le`: the row mass
  is at most `m (4 + ζ)`, so `(fullR A).eps ≥ 1/(2(m(4+ζ)+1))` is inverse polynomial;
* **`jmap M`** `= I + M` (linear), `jinv M = I − M`: `jinv_jmap`, `norm_le_jmap`
  (`‖u‖_n ≤ 2‖Ju‖_n`), `norm_apply_le_one` (`‖My‖_n ≤ 1` on the cube), `jmap_box`
  (`J([0,1]^n) ⊆ [0,2]^n`);
* **`tables_full`**: `tables_lifted` for `R = fullR A`, `J = jmap A.M`: the decoder reads a point
  of `A.polytope` solving the VI of `A` up to `2ρ/3`;
* **`strict_full_row`**, **`strict_full_col`**: the strict points of both lifted polytopes, of
  slack `strictSlack H (ζ/4) (fullR A).eps`;
* **`full_coord_bound`**, **`full_U_abs`**: the coordinate and the visible-array bounds;
* **`full_size`**: the number of terms of both row systems;
* **`full_coef`**: every coefficient of both row systems lies in `fixedCoef L ∪ fullCoef A`, where
  `fullCoef A = {0, ±1, −1/16, 1/n, −(1+ζ), 1−ζ}`; **`fullCoef_rat`** gives these as the explicit
  rationals of bit length `O(bits(ζ) + log n)`.
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

/-! ### The rows of a class (2) polytope -/

section Rows
variable (A : FullInstance)

/-- The rows `fullRows A` as `Rows`. -/
def fullR : Rows A.n (fullRows A).length :=
  ⟨fun j => ((fullRows A).get j).α, fun j => ((fullRows A).get j).β⟩

lemma boxRows_length {n : ℕ} : (boxRows : List (ARow (Fin n))).length = 2 * n := by
  simp [boxRows, List.length_flatMap, mul_comm]

/-- `m = 2n + 2|sets|`. -/
lemma fullR_m : (fullRows A).length = 2 * A.n + 2 * A.sets.length := by
  simp [fullRows, boxRows_length, List.length_flatMap, mul_comm]

lemma fullR_rows_iff (x : Fin A.n → ℝ) :
    x ∈ (fullR A).poly ↔ x ∈ polyOf (fullRows A) := by
  constructor
  · intro h r hr
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hr
    exact h j
  · intro h j
    exact h _ (List.get_mem _ _)

/-- **The polytope of the rows is the class (2) polytope.** -/
theorem fullR_poly : (fullR A).poly = A.polytope := by
  ext x; rw [fullR_rows_iff, polyOf_fullRows]

lemma fullR_cube : ∀ x ∈ (fullR A).poly, ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  intro x hx; rw [fullR_poly] at hx; exact hx.1

lemma x0_cube : ∀ i, 0 ≤ (A.x0 i : ℝ) ∧ (A.x0 i : ℝ) ≤ 1 := by
  intro i
  have h := A.strict_box i
  have hz : (0 : ℚ) < A.ζ := A.ζ_pos
  constructor
  · exact_mod_cast (by linarith [h.1] : (0 : ℚ) ≤ A.x0 i)
  · exact_mod_cast (by linarith [h.2] : A.x0 i ≤ 1)

/-- **The strict point**: `x₀` has slack `ζ/4` in every row. -/
theorem fullR_strict :
    ∀ j, ∑ i, (fullR A).α j i * (A.x0 i : ℝ) + (A.ζ : ℝ) / 4 ≤ (fullR A).β j := by
  intro j
  have := fullRows_strict A _ (List.get_mem (fullRows A) j)
  change dot _ _ ≤ _ at this
  simp only [dot] at this
  change ∑ i, ((fullRows A).get j).α i * _ + _ ≤ ((fullRows A).get j).β
  linarith

lemma x0_mem : (fun i => (A.x0 i : ℝ)) ∈ (fullR A).poly := by
  have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  intro j; linarith [fullR_strict A j]

lemma polytope_nonempty : A.polytope.Nonempty := ⟨_, fullR_poly A ▸ x0_mem A⟩

/-- Every row has `∑_i |α_i| + |β| ≤ 4 + ζ`. -/
lemma fullRows_row_mass : ∀ r ∈ fullRows A, ∑ i, |r.α i| + |r.β| ≤ 4 + (A.ζ : ℝ) := by
  have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  have hsingle : ∀ i : Fin A.n, ∑ k, |(Pi.single i (1 : ℝ) : Fin A.n → ℝ) k| = 1 := by
    intro i
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have hind : ∀ S ∈ A.sets, ∑ k, |ind S k| ≤ 3 := by
    intro S hS
    have : ∑ k, |ind S k| = (S.card : ℝ) := by
      have e : ∀ k, |ind S k| = ind S k := fun k => by unfold ind; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun k _ => e k]
      have h1 := dot_ind S (fun _ : Fin A.n => (1 : ℝ))
      simp only [dot, mul_one] at h1
      rw [h1]; simp
    rw [this]; exact_mod_cast A.card_le S hS
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, rfl | rfl⟩ := mem_boxRows.1 hr
    · simp only [Pi.neg_apply, abs_neg, hsingle, abs_zero]; linarith
    · simp only [hsingle, abs_one]; linarith
  · obtain ⟨S, hS, rfl | rfl⟩ := mem_fullRows_sets.1 hr
    · have := hind S hS
      simp only [abs_of_pos (by linarith : (0 : ℝ) < 1 + A.ζ)]; linarith
    · have := hind S hS
      simp only [Pi.neg_apply, abs_neg]
      have : |(A.ζ : ℝ) - 1| ≤ 1 + A.ζ := abs_le.2 ⟨by linarith, by linarith⟩
      linarith

/-- **The row mass is polynomial**: `mass ≤ m (4 + ζ)`. -/
theorem fullR_mass_le : (fullR A).mass ≤ (fullRows A).length * (4 + (A.ζ : ℝ)) := by
  unfold Rows.mass
  rw [← Finset.sum_add_distrib]
  calc ∑ j, (∑ i, |(fullR A).α j i| + |(fullR A).β j|) ≤ ∑ _j : Fin (fullRows A).length,
        (4 + (A.ζ : ℝ)) := Finset.sum_le_sum fun j _ =>
          fullRows_row_mass A _ (List.get_mem (fullRows A) j)
    _ = _ := by simp; ring

end Rows

/-! ### The matching operator `J = I + M` -/

section Jmap
variable {n : ℕ} (M : Matching (Fin n))

/-- `J = I + M`. -/
def jmap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u := u + M.apply u
  map_add' x y := by rw [M.apply_add]; abel
  map_smul' c x := by rw [M.apply_smul]; simp [smul_add]

/-- `J⁻¹ = I − M`. -/
def jinv (u : Fin n → ℝ) : Fin n → ℝ := u - M.apply u

lemma jmap_apply (u : Fin n → ℝ) : jmap M u = u + M.apply u := rfl

lemma jinv_jmap (u : Fin n → ℝ) : jinv M (jmap M u) = u := by
  simp only [jinv, jmap_apply, M.apply_add, M.apply_apply]; abel

lemma norm_eu_sq_l2 (u : Fin n → ℝ) : ‖eu u‖ ^ 2 = l2 u ^ 2 / n := by
  rw [norm_eu_sq, l2_sq]; simp [sqn, dot, sq]

/-- **`‖u‖_n ≤ 2 ‖J u‖_n`**: with `v = J u`, `u = v − M v`. -/
theorem norm_le_jmap (u : Fin n → ℝ) : ‖eu u‖ ≤ 2 * ‖eu (jmap M u)‖ := by
  set v := jmap M u
  have hMv : M.apply v = M.apply u := by
    simp only [v, jmap_apply, M.apply_add, M.apply_apply, add_zero]
  have hu : u = v + (-1 : ℝ) • M.apply v := by
    rw [hMv]; simp only [v, jmap_apply]; simp
  have hl : l2 u ≤ 2 * l2 v := by
    calc l2 u = l2 (v + (-1 : ℝ) • M.apply v) := by rw [← hu]
      _ ≤ l2 v + l2 ((-1 : ℝ) • M.apply v) := l2_add_le _ _
      _ = l2 v + l2 (M.apply v) := by rw [l2_smul]; simp
      _ ≤ 2 * l2 v := by linarith [M.l2_apply_le v]
  have h0 := l2_nonneg u
  have hsq : ‖eu u‖ ^ 2 ≤ (2 * ‖eu v‖) ^ 2 := by
    rw [mul_pow, norm_eu_sq_l2, norm_eu_sq_l2]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **`‖M y‖_n ≤ 1`** on the cube. -/
theorem norm_apply_le_one {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ‖eu (M.apply y)‖ ≤ 1 := by
  have hc := M.apply_mem_cube (x := y) hy
  have hsq : ‖eu (M.apply y)‖ ^ 2 ≤ 1 := by
    rw [norm_eu_sq, sqn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    calc ∑ i, (M.apply y i - (0 : Fin n → ℝ) i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            simp only [Pi.zero_apply, sub_zero]
            nlinarith [(hc i).1, (hc i).2]
      _ = n := by simp
  nlinarith [norm_nonneg (eu (M.apply y))]

/-- **`J([0,1]^n) ⊆ [0,2]^n`.** -/
theorem jmap_box {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) :
    0 ≤ jmap M x i ∧ jmap M x i ≤ 2 := by
  have hc := M.apply_mem_cube (x := x) hx i
  simp only [jmap_apply, Pi.add_apply]
  constructor <;> linarith [(hx i).1, (hx i).2, hc.1, hc.2]

end Jmap

/-! ### `thm:tables` for `core:full` -/

section Tables
variable (A : FullInstance) {H : ℕ}

lemma ipn_eq_gain (M : Matching (Fin A.n)) (x z : Fin A.n → ℝ) :
    ipn (z - x) (M.apply x) = gain M x z := by
  simp [ipn, gain, ndot, dot]

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **`thm:tables` for part `core:full` (soundness and decoding).** Row player on the lifted
polytope of `fullR A` with `A = id`, column player with `J = I + M`; for a finite joint law of
lifted points with `I(X;Y) ≤ L` and sum of regrets at most one, if `H ρ² > 9(6 C_L + 18·128 L)`,
some history's candidate `y = (I − M) readField(b̄)`, read from the column mean law `b̄` alone,
lies in the class (2) polytope `P` and has `gap_P(y; M) ≤ 2ρ/3`. -/
theorem tables_full (hn : 0 < A.n) (J : Joint X Y) (row : X → Lift A.n H (fullRows A).length)
    (col : Y → Lift A.n H (fullRows A).length)
    (hrow : ∀ x, InLift (fullR A) LinearMap.id (devLines H) (row x))
    (hcol : ∀ y, InLift (fullR A) (jmap A.M) (devLines H) (col y)) {L ρ : ℝ} (hρ : 0 < ρ)
    (hL : J.mutualInfo ≤ L)
    (hgap : ∀ p q, InLift (fullR A) LinearMap.id (devLines H) p →
      InLift (fullR A) (jmap A.M) (devLines H) q →
      (∑ y, J.pY y * pairL p.U (col y).law) + (∑ x, J.pX x * pairL q.U (row x).law) -
        ∑ x, ∑ y, J.μ x y * (pairL (row x).U (col y).law + pairL (col y).U (row x).law) ≤ 1)
    (hH : 9 * (6 * ((2 * L + 1 + 2 * eta0) / cS) + 18 * 128 * L) < H * ρ ^ 2) :
    ∃ ι k s o, jinv A.M (readField (meanLaw J fun y => (col y).law) ι k o s) ∈ A.polytope ∧
      GapLE A.polytope A.M (jinv A.M (readField (meanLaw J fun y => (col y).law) ι k o s))
        (2 * ρ / 3) := by
  obtain ⟨pr, hpr⟩ := exists_isProj (polytope_nonempty A) A.polytope_closed A.polytope_convex
  rw [← fullR_poly A] at hpr
  obtain ⟨ι, k, s, o, hmem, hvi⟩ := tables_lifted (fullR_cube A) hpr (jmap_apply A.M)
    (norm_le_jmap A.M) (jinv_jmap A.M) (fun y hy => norm_apply_le_one A.M (fullR_cube A y hy))
    (fun x hx => jmap_box A.M (fullR_cube A x hx)) hn J row col hrow hcol hρ hL hgap hH
  refine ⟨ι, k, s, o, fullR_poly A ▸ hmem, fun z hz => ?_⟩
  rw [← ipn_eq_gain]
  exact hvi z (by rw [fullR_poly]; exact hz)

lemma zeta4_pos : (0 : ℝ) < (A.ζ : ℝ) / 4 := by
  have : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  positivity

lemma id_x0_box : ∀ i, 0 ≤ (LinearMap.id : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ))
    (fun i => (A.x0 i : ℝ)) i ∧ (LinearMap.id : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ))
    (fun i => (A.x0 i : ℝ)) i ≤ 2 := fun i => ⟨(x0_cube A i).1, by
  change (A.x0 i : ℝ) ≤ 2; linarith [(x0_cube A i).2]⟩

/-- **The row player's lifted polytope has a strict point** of slack
`strictSlack H (ζ/4) (fullR A).eps`. -/
theorem strict_full_row (hn : 0 < A.n) :
    StrictLift (fullR A) LinearMap.id (devLines H) (strictSlack H ((A.ζ : ℝ) / 4) (fullR A).eps)
      (strictPt (devLines H) hn (fullR_strict A) (zeta4_pos A) (id_x0_box A) (fullR_cube A)) :=
  strict_point (devLines H) hn (fullR_strict A) (zeta4_pos A) (id_x0_box A) (fullR_cube A)

/-- **The column player's lifted polytope has a strict point** of the same slack. -/
theorem strict_full_col (hn : 0 < A.n) :
    StrictLift (fullR A) (jmap A.M) (devLines H) (strictSlack H ((A.ζ : ℝ) / 4) (fullR A).eps)
      (strictPt (devLines H) hn (fullR_strict A) (zeta4_pos A) (jmap_box A.M (x0_cube A))
        (fullR_cube A)) :=
  strict_point (devLines H) hn (fullR_strict A) (zeta4_pos A) (jmap_box A.M (x0_cube A))
    (fullR_cube A)

/-- **The slack is inverse polynomial**: at least `4^{-H} min(ζ/4, 1/(2(m(4+ζ)+1)), dLow H)`. -/
theorem full_slack_ge :
    (1 / 4 : ℝ) ^ H * min (min ((A.ζ : ℝ) / 4) (1 / (2 * ((fullRows A).length * (4 + (A.ζ : ℝ))
      + 1)))) (dLow H) ≤ strictSlack H ((A.ζ : ℝ) / 4) (fullR A).eps := by
  unfold strictSlack
  have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  have he : 1 / (2 * ((fullRows A).length * (4 + (A.ζ : ℝ)) + 1)) ≤ (fullR A).eps := by
    unfold Rows.eps
    have := fullR_mass_le A
    have := (fullR A).mass_nonneg
    gcongr
  gcongr

/-- **Every coordinate of a point of either lifted polytope is bounded** by
`coordCap (devLines H) (ζ/4)`, a constant of `H` and `ζ`. -/
theorem full_coord_bound {Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)}
    {p : Lift A.n H (fullRows A).length} (hp : InLift (fullR A) Aₗ (devLines H) p)
    (hn : 0 < A.n) : ∀ v, |vec p v| ≤ coordCap (devLines H) ((A.ζ : ℝ) / 4) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
    InLift.coord_bound (fullR_cube A) (fullR_strict A) (zeta4_pos A) hp hn
  rintro (x | x | x | x | x | x | x | x | x | x | x)
  · exact c1 _ _
  · exact c2 _ _ _ _
  · exact c3 _ _ _ _ _
  · exact c4 _ _ _ _ _
  · exact c5 _ _ _ _
  · exact c6 _ _ _ _
  · exact c7 _ _ _ _ _
  · exact c8 _ _ _
  · exact c9 _ _ _ _ _ _
  · exact c10 _ _ _ _ _
  · exact c11 _ _ _

/-- **The visible array `U` is bounded by a constant of `H`.** -/
theorem full_U_abs {Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)}
    {p : Lift A.n H (fullRows A).length} (hp : InLift (fullR A) Aₗ (devLines H) p)
    (hn : 0 < A.n) (ι : Addr A.n H) (φ : Table H) : |p.U ι φ| ≤ UCap (devLines H) H :=
  InLift.U_abs (fullR_cube A) (fullR_strict A) (zeta4_pos A) hp hn ι φ

/-- **Size.** With `m = 2n + 2|sets|`, either row system has at most `23 G S` terms. -/
theorem full_size (Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)) :
    ((liftRows (fullR A) Aₗ (devLines H)).map fun r => r.terms.length).sum ≤
      23 * sizeG (devLines H) A.n H (2 * A.n + 2 * A.sets.length) *
        rowCap A.n H (2 * A.n + 2 * A.sets.length) := by
  calc _ ≤ 23 * sizeG (devLines H) A.n H (fullRows A).length * rowCap A.n H (fullRows A).length :=
        liftRows_size (devLines H) (fullR A) Aₗ
    _ = _ := by rw [fullR_m]

end Tables

/-! ### The input coefficients of `core:full` -/

section Coef
variable (A : FullInstance)

/-- The input coefficients of a class (2) instance. -/
def fullCoef : Set ℝ :=
  {0, 1, -1, -(1 / 16), 1 / (A.n : ℝ), -(1 + (A.ζ : ℝ)), 1 - (A.ζ : ℝ)}

lemma fullRows_entries : ∀ r ∈ fullRows A, (∀ i, r.α i = 0 ∨ r.α i = 1 ∨ r.α i = -1) ∧
    (r.β = 0 ∨ r.β = 1 ∨ r.β = 1 + A.ζ ∨ r.β = A.ζ - 1) := by
  have hs : ∀ (i k : Fin A.n), (Pi.single i (1 : ℝ) : Fin A.n → ℝ) k = 0 ∨
      (Pi.single i (1 : ℝ) : Fin A.n → ℝ) k = 1 := by
    intro i k; by_cases h : k = i <;> simp [h]
  have hI : ∀ (S : Finset (Fin A.n)) k, ind S k = 0 ∨ ind S k = 1 := by
    intro S k; unfold ind; split_ifs <;> simp
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, rfl | rfl⟩ := mem_boxRows.1 hr
    · refine ⟨fun k => ?_, by simp⟩
      rcases hs i k with h | h <;> simp [h]
    · refine ⟨fun k => ?_, by simp⟩
      rcases hs i k with h | h <;> simp [h]
  · obtain ⟨S, hS, rfl | rfl⟩ := mem_fullRows_sets.1 hr
    · refine ⟨fun k => ?_, by simp⟩
      rcases hI S k with h | h <;> simp [h]
    · refine ⟨fun k => ?_, by simp⟩
      rcases hI S k with h | h <;> simp [h]

lemma toMatrix_id_entries (i i' : Fin A.n) :
    LinearMap.toMatrix' (LinearMap.id : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)) i i' = 0 ∨
      LinearMap.toMatrix' (LinearMap.id : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)) i i' = 1 := by
  rw [LinearMap.toMatrix'_id]
  by_cases h : i = i' <;> simp [Matrix.one_apply, h]

lemma toMatrix_jmap_entries {n : ℕ} (M : Matching (Fin n)) (i i' : Fin n) :
    LinearMap.toMatrix' (jmap M) i i' = 0 ∨ LinearMap.toMatrix' (jmap M) i i' = 1 := by
  rw [LinearMap.toMatrix'_apply, jmap_apply]
  simp only [Pi.add_apply, Matching.apply]
  rcases hsrc : M.src i with _ | k
  · by_cases h : i = i' <;> simp [h]
  · by_cases h : i = i'
    · subst h
      have hk : k ≠ i := fun hk => by
        have := M.sq_zero i k hsrc; rw [hk, hsrc] at this; cases this
      simp [hk]
    · by_cases hk : k = i' <;> simp [h, hk]

/-- **The input coefficients lie in `fullCoef A`** for `A = id` and for `A = J`. -/
theorem inputCoef_full {Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)}
    (hA : ∀ i i', LinearMap.toMatrix' Aₗ i i' = 0 ∨ LinearMap.toMatrix' Aₗ i i' = 1) :
    inputCoef (fullR A) Aₗ ⊆ fullCoef A := by
  intro c hc
  simp only [inputCoef, Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hc
  simp only [fullCoef, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hc with (((⟨⟨j, i⟩, rfl⟩ | ⟨⟨j, i⟩, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨i, i'⟩, rfl⟩) | rfl
  · have e : (fullR A).α j i = ((fullRows A).get j).α i := rfl
    rcases (fullRows_entries A _ (List.get_mem (fullRows A) j)).1 i with h | h | h <;>
      rw [e, h] <;> norm_num
  · have e : (fullR A).α j i = ((fullRows A).get j).α i := rfl
    rcases (fullRows_entries A _ (List.get_mem (fullRows A) j)).1 i with h | h | h <;>
      rw [e, h] <;> norm_num
  · have e : (fullR A).β j = ((fullRows A).get j).β := rfl
    rcases (fullRows_entries A _ (List.get_mem (fullRows A) j)).2 with h | h | h | h <;>
      rw [e, h] <;> norm_num
  · rcases hA i i' with h | h <;> simp [h]
  · simp

variable {H : ℕ}

/-- **Coefficients of both row systems**: right sides in `fixedCoef L`, coefficients in
`fixedCoef L ∪ fullCoef A`, `L = devLines H`. -/
theorem full_coef {Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)}
    (hA : ∀ i i', LinearMap.toMatrix' Aₗ i i' = 0 ∨ LinearMap.toMatrix' Aₗ i i' = 1) :
    ∀ r ∈ liftRows (fullR A) Aₗ (devLines H), r.rhs ∈ fixedCoef (devLines H) ∧
      ∀ t ∈ r.terms, t.2 ∈ fixedCoef (devLines H) ∪ fullCoef A := by
  intro r hr
  obtain ⟨h1, h2⟩ := liftRows_coef (devLines H) (fullR A) Aₗ r hr
  refine ⟨h1, fun t ht => ?_⟩
  rcases h2 t ht with h | h
  · exact Or.inl h
  · exact Or.inr (inputCoef_full A hA h)

theorem full_coef_row : ∀ r ∈ liftRows (fullR A) LinearMap.id (devLines H),
    r.rhs ∈ fixedCoef (devLines H) ∧ ∀ t ∈ r.terms, t.2 ∈ fixedCoef (devLines H) ∪ fullCoef A :=
  full_coef A (toMatrix_id_entries A)

theorem full_coef_col : ∀ r ∈ liftRows (fullR A) (jmap A.M) (devLines H),
    r.rhs ∈ fixedCoef (devLines H) ∧ ∀ t ∈ r.terms, t.2 ∈ fixedCoef (devLines H) ∪ fullCoef A :=
  full_coef A (toMatrix_jmap_entries A.M)

/-- A rational `a/b` with `|a|, b ≤ B`, `b > 0`: bit length `O(log B)`. -/
def SmallRat (B : ℕ) (q : ℚ) : Prop := ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ a.natAbs ≤ B ∧ b ≤ B ∧ q = a / b

/-- The bit bound of a class (2) instance: `|num ζ| + den ζ + n + 16`. -/
def fullBits : ℕ := A.ζ.num.natAbs + A.ζ.den + A.n + 16

/-- **Bit bound of the input coefficients**: every element of `fullCoef A` is a rational `a/b`
with `|a|, b ≤ |num ζ| + den ζ + n + 16`. -/
theorem fullCoef_small (hn : 0 < A.n) :
    ∀ c ∈ fullCoef A, ∃ q : ℚ, (q : ℝ) = c ∧ SmallRat (fullBits A) q := by
  have hd := A.ζ.den_pos
  have hζ : (A.ζ.num : ℚ) / A.ζ.den = A.ζ := Rat.num_div_den A.ζ
  have hB : 16 ≤ fullBits A := by unfold fullBits; omega
  intro c hc
  simp only [fullCoef, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, 0, 1, by omega, by simp, by omega, by simp⟩
  · exact ⟨1, by simp, 1, 1, by omega, by simp; omega, by omega, by simp⟩
  · exact ⟨-1, by simp, -1, 1, by omega, by simp; omega, by omega, by simp⟩
  · exact ⟨-(1 / 16), by push_cast; ring, -1, 16, by omega, by simp; omega, hB, by push_cast; ring⟩
  · refine ⟨1 / (A.n : ℚ), by push_cast; ring, 1, A.n, hn, by simp; omega,
      by unfold fullBits; omega, by push_cast; ring⟩
  · refine ⟨-(1 + A.ζ), by push_cast; ring, -(A.ζ.den + A.ζ.num), A.ζ.den, hd, ?_,
      by unfold fullBits; omega, ?_⟩
    · unfold fullBits; omega
    · have hd' : (A.ζ.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      conv_lhs => rw [← hζ]
      field_simp; push_cast; ring
  · refine ⟨1 - A.ζ, by push_cast; ring, A.ζ.den - A.ζ.num, A.ζ.den, hd, ?_,
      by unfold fullBits; omega, ?_⟩
    · unfold fullBits; omega
    · have hd' : (A.ζ.den : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      conv_lhs => rw [← hζ]
      field_simp; push_cast; ring

end Coef

end Lemmata.SparseEquilibria.Exchange
