module

public import Lemmata.SparseEquilibria.ProdRows
public import Lemmata.SparseEquilibria.FullTables

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# One alphabet for the product of both `core:full` lifts (`thm:finite`, "One alphabet")

"Let `S` be their Cartesian product, with visible arrays `(a, U, b, V)` of length `m̄`. … Let `B`
be an integer exceeding one plus the absolute bound on the four visible arrays and put `C = 16B`.
For `z ∈ S` define a letter distribution `p(z)` whose first four blocks are
`(1/(C m̄)) (a, B𝟙 − U, b, B𝟙 − V)`. … the four blocks have total mass at most `3/8` because the
densities have mean one. For every inequality of `S` add a letter whose probability is a common
inverse-polynomial multiple of its slack, small enough that these probabilities sum to at most
`1/4`, and a last letter for the remaining mass. The strict point of `S` gives a letter law `p_*`
with minimum entry `β_* > 0`, inverse polynomial. … Then `E ∩ Δ_d = p(S)`."

For a class (2) instance `A` and depth `H` (`0 < A.n`):

* `ULin ι φ`: `x ↦ U(ofVec x)(ι, φ)` is linear (`ULin_apply`);
* `finRows A H = prodRows (rows of the row lift, id) (rows of the column lift, I + M)` over
  `FVar ⊕ FVar`; **`satAll_finRows`**: its points are the pairs of lifted points;
* `capB = ⌈UCap⌉₊ + 2`, `mBar = |Addr| · |Table|`, `finScale = 1/(16 capB · mBar)`; visible letters
  `FinVis = Bool × Bool × Addr × Table` (player, block, ι, φ): the density letter
  `finScale · |Table| · law(ι, φ)` (so `a = |Table| · law` has mean one) and the array letter
  `finScale · (capB − U(ι, φ))` (`finVis_law`, `finVis_U`);
* **`finLetter A H hn`**: the `LetterMap` of `finRows` with these letters, slack multiplier
  `slackγ (finRows A H) coordCap`, and the last letter; **`finLetter_nonneg`**,
  **`finLetter_slice`** (`eq:slice`: `E ∩ Δ = p(S)`);
* **`finStrict`**: the pair of strict points of `strict_full_row/_col` is in `S`;
  **`finLetter_strict_ge`**: every letter of `p_* = p(finStrict)` is at least
  `βStar = min (min (finScale · min δ 1) (γ δ)) (3/8)` with `δ = strictSlack H (ζ/4) (fullR A).eps`,
  and `βStar > 0` (`βStar_pos`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

/-! ### `U` is linear in the coordinates -/

section ULin
variable {n H m : ℕ}

/-- `x ↦ U(ofVec x)(ι, φ)` as a linear functional. -/
def ULin (ι : Addr n H) (φ : Table H) : (LVar n H m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (ofVec x).U ι φ
  map_add' x y := by
    simp only [Lift.U, ofVec, Pi.add_apply]
    rw [add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
  map_smul' c x := by
    simp only [Lift.U, ofVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun s _ => ?_
    split_ifs <;> ring

@[simp] lemma ULin_apply (ι : Addr n H) (φ : Table H) (x : LVar n H m → ℝ) :
    ULin ι φ x = (ofVec x).U ι φ := rfl

end ULin

/-! ### The product row system -/

variable (A : FullInstance) (H : ℕ)

/-- The variables of either lift. -/
abbrev FVar := LVar A.n H (fullRows A).length

/-- The rows of the product of the row lift (`id`) and the column lift (`I + M`). -/
def finRows : List (SRow (FVar A H ⊕ FVar A H)) :=
  prodRows (liftRows (fullR A) LinearMap.id (devLines H))
    (liftRows (fullR A) (jmap A.M) (devLines H))

variable {A H}

/-- **The points of `S`**: pairs of points of the two lifted polytopes. -/
theorem satAll_finRows (z : FVar A H ⊕ FVar A H → ℝ) :
    SatAll (finRows A H) z ↔ InLift (fullR A) LinearMap.id (devLines H) (ofVec (z ∘ Sum.inl)) ∧
      InLift (fullR A) (jmap A.M) (devLines H) (ofVec (z ∘ Sum.inr)) := by
  rw [finRows, satAll_prodRows, ← rows_iff_inLift, ← rows_iff_inLift]
  rfl

/-! ### The constants and the visible letters -/

variable (H) in
/-- `B = ⌈UCap⌉₊ + |Table| + 2`, an integer exceeding one plus the bound on the visible arrays:
`|U| ≤ UCap` and the densities `|Table| · law ≤ |Table|`. -/
def capB : ℝ := ((⌈UCap (devLines H) H⌉₊ + Fintype.card (Table H) + 2 : ℕ) : ℝ)

lemma capB_ge_two : (2 : ℝ) ≤ capB H := by
  unfold capB; push_cast
  linarith [(Nat.cast_nonneg ⌈UCap (devLines H) H⌉₊ : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg (Fintype.card (Table H)) : (0 : ℝ) ≤ _)]

lemma UCap_add_one_lt : UCap (devLines H) H + 1 < capB H := by
  unfold capB; push_cast
  linarith [Nat.le_ceil (UCap (devLines H) H),
    (Nat.cast_nonneg (Fintype.card (Table H)) : (0 : ℝ) ≤ _)]

/-- The densities are below `B`: `|Table| + 1 < B`. -/
lemma card_table_add_one_lt : (Fintype.card (Table H) : ℝ) + 1 < capB H := by
  unfold capB; push_cast
  linarith [(Nat.cast_nonneg ⌈UCap (devLines H) H⌉₊ : (0 : ℝ) ≤ _)]

variable (A H) in
/-- `m̄ = |Addr| · |Table|`. -/
def mBar : ℝ := (Fintype.card (Addr A.n H) : ℝ) * Fintype.card (Table H)

lemma mBar_pos (hn : 0 < A.n) : 0 < mBar A H := by
  unfold mBar
  have : Nonempty (Fin A.n) := ⟨⟨0, hn⟩⟩
  positivity

variable (A H) in
/-- `1/(C m̄)`, `C = 16 B`. -/
def finScale : ℝ := 1 / (16 * capB H * mBar A H)

lemma finScale_pos (hn : 0 < A.n) : 0 < finScale A H := by
  unfold finScale; have := mBar_pos (H := H) hn; have := capB_ge_two (H := H); positivity

/-- The visible letters: player, block (`false`: density, `true`: array), list, table. -/
abbrev FinVis (A : FullInstance) (H : ℕ) := Bool × Bool × Addr A.n H × Table H

/-- The player's finSide of the product. -/
def finSide : Bool → FVar A H → FVar A H ⊕ FVar A H
  | false => Sum.inl
  | true => Sum.inr

variable (A H) in
/-- The linear part of the visible letters. -/
def finVisL : FinVis A H → (FVar A H ⊕ FVar A H → ℝ) →ₗ[ℝ] ℝ
  | (b, false, ι, φ) => (finScale A H * Fintype.card (Table H)) •
      (LinearMap.proj (vLaw ι φ) ∘ₗ LinearMap.funLeft ℝ ℝ (finSide b))
  | (b, true, ι, φ) => (-finScale A H) • (ULin ι φ ∘ₗ LinearMap.funLeft ℝ ℝ (finSide b))

variable (A H) in
/-- The constant part of the visible letters. -/
def finVisC : FinVis A H → ℝ
  | (_, false, _, _) => 0
  | (_, true, _, _) => finScale A H * capB H

lemma finVis_law (b : Bool) (ι : Addr A.n H) (φ : Table H) (z : FVar A H ⊕ FVar A H → ℝ) :
    finVisL A H (b, false, ι, φ) z + finVisC A H (b, false, ι, φ) =
      finScale A H * Fintype.card (Table H) * (ofVec (z ∘ finSide b)).law ι φ := by
  simp [finVisL, finVisC, ofVec, LinearMap.funLeft]

lemma finVis_U (b : Bool) (ι : Addr A.n H) (φ : Table H) (z : FVar A H ⊕ FVar A H → ℝ) :
    finVisL A H (b, true, ι, φ) z + finVisC A H (b, true, ι, φ) =
      finScale A H * (capB H - (ofVec (z ∘ finSide b)).U ι φ) := by
  simp [finVisL, finVisC, LinearMap.funLeft]
  ring

/-! ### The letter map -/

variable (A H) in
/-- The coordinate bound of both lifts. -/
def finK : ℝ := coordCap (devLines H) ((A.ζ : ℝ) / 4)

variable (A H) in
/-- The slack multiplier. -/
abbrev finγ : ℝ := slackγ (finRows A H) (finK A H)

/-- Either finSide of a point of `S` is a lifted point. -/
lemma finSide_inLift {z : FVar A H ⊕ FVar A H → ℝ} (hz : SatAll (finRows A H) z) (b : Bool) :
    ∃ Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ),
      InLift (fullR A) Aₗ (devLines H) (ofVec (z ∘ finSide b)) := by
  have := (satAll_finRows z).mp hz
  cases b
  · exact ⟨_, this.1⟩
  · exact ⟨_, this.2⟩

/-- The visible mass of one player: at most `3/16`. -/
lemma finSide_mass {Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ)} {q : Lift A.n H (fullRows A).length}
    (hq : InLift (fullR A) Aₗ (devLines H) q) (hn : 0 < A.n) :
    (∑ ι : Addr A.n H, ∑ φ : Table H, finScale A H * Fintype.card (Table H) * q.law ι φ) +
      (∑ ι : Addr A.n H, ∑ φ : Table H, finScale A H * (capB H - q.U ι φ)) ≤ 3 / 16 := by
  have hs := finScale_pos (H := H) hn
  have hB := capB_ge_two (H := H)
  have hlaw : (∑ ι : Addr A.n H, ∑ φ : Table H, finScale A H * Fintype.card (Table H) * q.law ι φ) =
      finScale A H * mBar A H := by
    simp only [← mul_sum, hq.law_sum, mul_one, sum_const, card_univ, nsmul_eq_mul, mBar]
  have hU : (∑ ι : Addr A.n H, ∑ φ : Table H, finScale A H * (capB H - q.U ι φ)) ≤
      finScale A H * (mBar A H * (2 * capB H)) := by
    have : ∀ ι φ, finScale A H * (capB H - q.U ι φ) ≤ finScale A H * (2 * capB H) := fun ι φ => by
      have := (abs_le.mp (full_U_abs A hq hn ι φ)).1
      have := UCap_add_one_lt (H := H)
      gcongr; linarith
    calc _ ≤ ∑ ι : Addr A.n H, ∑ φ : Table H, finScale A H * (2 * capB H) :=
          sum_le_sum fun ι _ => sum_le_sum fun φ _ => this ι φ
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mBar]; ring
  have hm := mBar_pos (H := H) hn
  have e : finScale A H * mBar A H = 1 / (16 * capB H) := by
    unfold finScale; field_simp
  rw [hlaw]
  calc _ ≤ finScale A H * mBar A H + finScale A H * (mBar A H * (2 * capB H)) := by linarith
    _ = 1 / (16 * capB H) + 1 / 8 := by
        rw [show finScale A H * (mBar A H * (2 * capB H)) =
          finScale A H * mBar A H * (2 * capB H) by ring, e]
        field_simp; ring
    _ ≤ 3 / 16 := by
        have : 1 / (16 * capB H) ≤ 1 / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith

/-- The visible letters are nonnegative with mass at most `3/8` on `S`, and the coordinates of
`S` are bounded by `finK`. -/
theorem finVisOK (hn : 0 < A.n) : VisOK (finRows A H) (finVisL A H) (finVisC A H) (finK A H) where
  nonneg z hz := by
    rintro ⟨b, k, ι, φ⟩
    obtain ⟨Aₗ, hq⟩ := finSide_inLift hz b
    have hs := finScale_pos (H := H) hn
    cases k
    · rw [finVis_law]
      have := (hq.law_pos ι φ).le
      positivity
    · rw [finVis_U]
      have := (abs_le.mp (full_U_abs A hq hn ι φ)).2
      have := UCap_add_one_lt (H := H)
      exact mul_nonneg hs.le (by linarith)
  mass z hz := by
    have e : ∀ b, (∑ k : Bool, ∑ ι : Addr A.n H, ∑ φ : Table H,
        (finVisL A H (b, k, ι, φ) z + finVisC A H (b, k, ι, φ))) =
        (∑ ι : Addr A.n H, ∑ φ : Table H,
          finScale A H * Fintype.card (Table H) * (ofVec (z ∘ finSide b)).law ι φ) +
        (∑ ι : Addr A.n H, ∑ φ : Table H, finScale A H * (capB H - (ofVec (z ∘ finSide b)).U ι φ)) := by
      intro b
      rw [Fintype.sum_bool, add_comm]
      simp only [finVis_law, finVis_U]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    rw [e true, e false]
    obtain ⟨_, h1⟩ := finSide_inLift hz true
    obtain ⟨_, h0⟩ := finSide_inLift hz false
    linarith [finSide_mass h1 hn, finSide_mass h0 hn]
  coord z hz := by
    rintro (v | v)
    · have := full_coord_bound A ((satAll_finRows z).mp hz).1 hn v
      rwa [vec_ofVec] at this
    · have := full_coord_bound A ((satAll_finRows z).mp hz).2 hn v
      rwa [vec_ofVec] at this

variable (A H) in
/-- **The letter map of `thm:finite`.** -/
def finLetter : LetterMap (finRows A H) (Alph (FinVis A H) (finRows A H)) :=
  mkLetter (finRows A H) (finVisL A H) (finVisC A H) (slackγ (finRows A H) (finK A H))
    (slackγ_pos _ _)

/-- The letter law is nonnegative on `S`. -/
theorem finLetter_nonneg (hn : 0 < A.n) :
    ∀ z, SatAll (finRows A H) z → ∀ l, 0 ≤ (finLetter A H).p z l :=
  mkLetter_nonneg (finVisOK hn)

/-- **`eq:slice`**: `E ∩ Δ = p(S)` for the letter map of `thm:finite`. -/
theorem finLetter_slice (hn : 0 < A.n) :
    {v | v ∈ (finLetter A H).sliceE ∧ (∀ l, 0 ≤ v l) ∧ ∑ l, v l = 1} =
      (finLetter A H).p '' {z | SatAll (finRows A H) z} :=
  mkLetter_slice (finVisOK hn)

/-! ### The strict letter law -/

variable (A H) in
/-- The slack of the strict points. -/
def finδ : ℝ := strictSlack H ((A.ζ : ℝ) / 4) (fullR A).eps

lemma finδ_pos : 0 < finδ A H := by
  unfold finδ strictSlack
  have : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  have := (fullR A).eps_pos
  have := dLow_pos (H := H)
  positivity

/-- The strict point of `S`: the pair of strict points. -/
def finStrict (hn : 0 < A.n) : FVar A H ⊕ FVar A H → ℝ :=
  Sum.elim (vec (strictPt (devLines H) hn (fullR_strict A) (zeta4_pos A) (id_x0_box A)
      (fullR_cube A)))
    (vec (strictPt (devLines H) hn (fullR_strict A) (zeta4_pos A) (jmap_box A.M (x0_cube A))
      (fullR_cube A)))

lemma finStrict_side (hn : 0 < A.n) (b : Bool) : ∃ Aₗ : (Fin A.n → ℝ) →ₗ[ℝ] (Fin A.n → ℝ),
    StrictLift (fullR A) Aₗ (devLines H) (finδ A H) (ofVec (finStrict hn ∘ finSide b)) := by
  cases b
  · exact ⟨_, strict_full_row A hn⟩
  · exact ⟨_, strict_full_col A hn⟩

/-- The strict point lies in `S`. -/
theorem finStrict_mem (hn : 0 < A.n) : SatAll (finRows A H) (finStrict hn) :=
  (satAll_finRows _).mpr ⟨(strict_full_row A hn).inLift, (strict_full_col A hn).inLift⟩

lemma finStrict_rows (hn : 0 < A.n) : StrictRows (finδ A H) (finRows A H) (finStrict hn) :=
  strictRows_prod (strict_full_row A hn).rows (strict_full_col A hn).rows

variable (A H) in
/-- The minimum letter probability `β_*` of the strict law. -/
def βStar : ℝ :=
  min (min (finScale A H * min (finδ A H) 1) (finγ A H * finδ A H)) (3 / 8)

lemma βStar_pos (hn : 0 < A.n) : 0 < βStar A H := by
  unfold βStar
  have := finScale_pos (H := H) hn
  have := finδ_pos (A := A) (H := H)
  have : 0 < finγ A H := slackγ_pos _ _
  apply lt_min (lt_min _ _) (by norm_num) <;> positivity

/-- **The strict letter law has every entry at least `β_*`.** -/
theorem finLetter_strict_ge (hn : 0 < A.n) (l : Alph (FinVis A H) (finRows A H)) :
    βStar A H ≤ (finLetter A H).p (finStrict hn) l := by
  have hs := finScale_pos (H := H) hn
  have hδ := finδ_pos (A := A) (H := H)
  rcases l with ⟨b, k, ι, φ⟩ | j | u
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    change _ ≤ finVisL A H (b, k, ι, φ) (finStrict hn) + finVisC A H (b, k, ι, φ)
    obtain ⟨Aₗ, hq⟩ := finStrict_side (H := H) hn b
    cases k
    · rw [finVis_law]
      have h1 := hq.law_low ι φ
      have h2 := lawLow_pos (H := H)
      have hc : (1 : ℝ) ≤ Fintype.card (Table H) := by
        exact_mod_cast Fintype.card_pos (α := Table H)
      have : min (finδ A H) 1 ≤
          Fintype.card (Table H) * (ofVec (finStrict hn ∘ finSide b)).law ι φ := by
        refine (min_le_left _ _).trans ?_
        nlinarith
      rw [mul_assoc]; gcongr
    · rw [finVis_U]
      have := (abs_le.mp (full_U_abs A hq.inLift hn ι φ)).2
      have := UCap_add_one_lt (H := H)
      gcongr
      exact (min_le_right _ _).trans (by linarith)
  · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
    unfold finLetter
    rw [mkLetter_slack]
    have := (finStrict_rows (H := H) hn).slack_ge (prodRows_nontriv _ _) j
    have : 0 < finγ A H := slackγ_pos _ _
    gcongr
  · exact (min_le_right _ _).trans (mkLetter_last_ge (finVisOK hn) (finStrict_mem hn) u)

end Lemmata.SparseEquilibria.Exchange
