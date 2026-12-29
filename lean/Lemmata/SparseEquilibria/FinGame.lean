module

public import Lemmata.SparseEquilibria.FullStrings

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The matchings `D₁, D₂`, the letter identity and the bound on `G_k` (`thm:finite`)

"For two strings let `Z` and `W` be their empirical letter distributions. Let `D₁` be the partial
permutation matching the second block of the alphabet, as seen by the row player, entry by entry
with the third block, as seen by the column player, and `D₂` the one matching the first block with
the fourth. Put `D̄ = m̄ C²` and define … `G_k = D̄ Zᵀ D_k W`. For independent letters drawn from
`p(z)` and `p(z')`, since the densities have mean one,
`−D̄ p(z)ᵀ D₁ p(z') = ⟨U, b'⟩_{m̄} − B`, `−D̄ p(z)ᵀ D₂ p(z') = ⟨a, V'⟩_{m̄} − B` (`eq:letter`),
where `U, a` belong to `z` and `b', V'` to `z'`. Every `G_k` is nonnegative and bounded by `D̄`."

For a class (2) instance `A` (`0 < A.n`), with `p = finLetter A H`:

* `finDbar = m̄ (16B)²`; `pairD1 v w = Σ_{ι,φ} v(row, array, ι, φ) · w(column, density, ι, φ)`
  (`vᵀ D₁ w`), `pairD2 v w = Σ_{ι,φ} v(row, density, ι, φ) · w(column, array, ι, φ)` (`vᵀ D₂ w`);
* **`finLetter_D1`**, **`finLetter_D2`** (`eq:letter`): for `z, z' ∈ S`,
  `−D̄ p(z)ᵀD₁p(z') = pairL U(z_row) law(z'_col) − B` and
  `−D̄ p(z)ᵀD₂p(z') = pairL U(z'_col) law(z_row) − B`;
* `emp s`: the empirical letter law of a string (`emp_nonneg`, `emp_mass`);
* `finG1`, `finG2`: `G_k(s, t) = D̄ · emp(s)ᵀ D_k emp(t)`; **`finG1_bounds`**, **`finG2_bounds`**:
  `0 ≤ G_k ≤ D̄` (strings of positive length).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax

variable {A : FullInstance} {H : ℕ}

variable (A H) in
/-- `D̄ = m̄ C²`, `C = 16 B`. -/
def finDbar : ℝ := mBar A H * (16 * capB H) ^ 2

/-- The alphabet of `thm:finite`. -/
abbrev FinAlph (A : FullInstance) (H : ℕ) := Alph (FinVis A H) (finRows A H)

/-- `vᵀ D₁ w`: the row player's array block against the column player's density block. -/
def pairD1 (v w : FinAlph A H → ℝ) : ℝ :=
  ∑ ι : Addr A.n H, ∑ φ : Table H, v (.inl (false, true, ι, φ)) * w (.inl (true, false, ι, φ))

/-- `vᵀ D₂ w`: the row player's density block against the column player's array block. -/
def pairD2 (v w : FinAlph A H → ℝ) : ℝ :=
  ∑ ι : Addr A.n H, ∑ φ : Table H, v (.inl (false, false, ι, φ)) * w (.inl (true, true, ι, φ))

lemma finLetter_vis (z : FVar A H ⊕ FVar A H → ℝ) (a : FinVis A H) :
    (finLetter A H).p z (.inl a) = finVisL A H a z + finVisC A H a := rfl

lemma card_addr : (Fintype.card (Addr A.n H) : ℝ) = (A.n : ℝ) ^ H := by
  simp

/-- The scaling identity `D̄ (1/(C m̄))² |Table| = 1/|Addr|`. -/
lemma dbar_scale (hn : 0 < A.n) :
    finDbar A H * (finScale A H * (finScale A H * Fintype.card (Table H))) =
      1 / (Fintype.card (Addr A.n H) : ℝ) := by
  have hm := mBar_pos (H := H) hn
  have hB := capB_ge_two (H := H)
  have hN : (0 : ℝ) < Fintype.card (Addr A.n H) := by
    have : Nonempty (Fin A.n) := ⟨⟨0, hn⟩⟩
    exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card (Table H) := by exact_mod_cast Fintype.card_pos
  unfold finDbar finScale mBar
  field_simp

/-- The core computation of `eq:letter`: `−D̄ Σ (scale (B − U)) (scale |Table| law') =
pairL U law' − B` for a law with `Σ_φ law' = 1`. -/
lemma letter_core (hn : 0 < A.n) (U law : Addr A.n H → Table H → ℝ)
    (hl : ∀ ι, ∑ φ, law ι φ = 1) :
    -finDbar A H * (∑ ι : Addr A.n H, ∑ φ : Table H,
      finScale A H * (capB H - U ι φ) * (finScale A H * Fintype.card (Table H) * law ι φ)) =
      pairL U law - capB H := by
  have hN : (0 : ℝ) < Fintype.card (Addr A.n H) := by
    have : Nonempty (Fin A.n) := ⟨⟨0, hn⟩⟩
    exact_mod_cast Fintype.card_pos
  have e : (∑ ι : Addr A.n H, ∑ φ : Table H,
      finScale A H * (capB H - U ι φ) * (finScale A H * Fintype.card (Table H) * law ι φ)) =
      (finScale A H * (finScale A H * Fintype.card (Table H))) *
        (capB H * Fintype.card (Addr A.n H) - ∑ ι, ∑ φ, law ι φ * U ι φ) := by
    rw [mul_sub, mul_sum]
    have : ∀ ι, ∑ φ : Table H, finScale A H * (capB H - U ι φ) *
        (finScale A H * Fintype.card (Table H) * law ι φ) =
        finScale A H * (finScale A H * Fintype.card (Table H)) * capB H -
          finScale A H * (finScale A H * Fintype.card (Table H)) * ∑ φ, law ι φ * U ι φ := by
      intro ι
      have h1 := hl ι
      have : ∑ φ : Table H, finScale A H * (capB H - U ι φ) *
          (finScale A H * Fintype.card (Table H) * law ι φ) =
          ∑ φ, (finScale A H * (finScale A H * Fintype.card (Table H)) * capB H * law ι φ -
            finScale A H * (finScale A H * Fintype.card (Table H)) * (law ι φ * U ι φ)) :=
        sum_congr rfl fun φ _ => by ring
      rw [this, sum_sub_distrib, ← mul_sum, h1, mul_one, ← mul_sum]
    rw [sum_congr rfl fun ι _ => this ι, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hd := dbar_scale (H := H) hn
  rw [e]
  unfold pairL avg
  rw [← card_addr]
  calc -finDbar A H * (finScale A H * (finScale A H * Fintype.card (Table H)) *
        (capB H * Fintype.card (Addr A.n H) - ∑ ι, ∑ φ, law ι φ * U ι φ))
      = -(finDbar A H * (finScale A H * (finScale A H * Fintype.card (Table H)))) *
        (capB H * Fintype.card (Addr A.n H) - ∑ ι, ∑ φ, law ι φ * U ι φ) := by ring
    _ = _ := by rw [hd]; field_simp; ring

/-- **`eq:letter`, first identity**: `−D̄ p(z)ᵀ D₁ p(z') = ⟨U, b'⟩_{m̄} − B`, with `U` the array of
the row role of `z` and `b'` the density of the column role of `z'`. -/
theorem finLetter_D1 (hn : 0 < A.n) (z : FVar A H ⊕ FVar A H → ℝ) {z' : FVar A H ⊕ FVar A H → ℝ}
    (hz' : SatAll (finRows A H) z') :
    -finDbar A H * pairD1 ((finLetter A H).p z) ((finLetter A H).p z') =
      pairL (ofVec (z ∘ finSide false)).U (ofVec (z' ∘ finSide true)).law - capB H := by
  unfold pairD1
  simp only [finLetter_vis, finVis_U, finVis_law]
  exact letter_core hn _ _ ((satAll_finRows z').mp hz').2.law_sum

/-- **`eq:letter`, second identity**: `−D̄ p(z)ᵀ D₂ p(z') = ⟨a, V'⟩_{m̄} − B`, with `a` the density
of the row role of `z` and `V'` the array of the column role of `z'`. -/
theorem finLetter_D2 (hn : 0 < A.n) {z : FVar A H ⊕ FVar A H → ℝ} (z' : FVar A H ⊕ FVar A H → ℝ)
    (hz : SatAll (finRows A H) z) :
    -finDbar A H * pairD2 ((finLetter A H).p z) ((finLetter A H).p z') =
      pairL (ofVec (z' ∘ finSide true)).U (ofVec (z ∘ finSide false)).law - capB H := by
  unfold pairD2
  simp only [finLetter_vis, finVis_U, finVis_law]
  have := letter_core hn (ofVec (z' ∘ finSide true)).U (ofVec (z ∘ finSide false)).law
    ((satAll_finRows z).mp hz).1.law_sum
  rw [← this]
  congr 1
  exact sum_congr rfl fun ι _ => sum_congr rfl fun φ _ => by ring

/-! ### Empirical letter laws and the bound on `G_k` -/

section Emp
variable {Λ : Type*} [Fintype Λ] {lam : ℕ}

/-- The empirical letter law of a string. -/
def emp (s : Str Λ lam) (l : Λ) : ℝ := ((univ.filter fun i => s i = l).card : ℝ) / lam

omit [Fintype Λ] in
lemma emp_nonneg (s : Str Λ lam) (l : Λ) : 0 ≤ emp s l := by unfold emp; positivity

lemma emp_mass (hl : 0 < lam) (s : Str Λ lam) : ∑ l, emp s l = 1 := by
  unfold emp
  rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast hl.ne')]
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin lam))) (t := univ)
    (f := s) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this.symm

lemma emp_le_one (hl : 0 < lam) (s : Str Λ lam) (l : Λ) : emp s l ≤ 1 := by
  rw [← emp_mass hl s]
  exact single_le_sum (fun l _ => emp_nonneg s l) (mem_univ l)

end Emp

/-- A sum of a nonnegative function along an injection is at most its total sum. -/
lemma sum_comp_le_of_inj {α β : Type*} [Fintype α] [Fintype β] {f : α → β}
    (hf : Function.Injective f) {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) : ∑ a, g (f a) ≤ ∑ b, g b := by
  calc ∑ a, g (f a) = ∑ b ∈ univ.map ⟨f, hf⟩, g b := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ b, g b := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hg b

/-- A bilinear matching form of probability vectors lies in `[0, 1]`. -/
lemma matching_bounds {Λ : Type*} [Fintype Λ] {f g : Addr A.n H × Table H → Λ}
    (hf : Function.Injective f) {v w : Λ → ℝ} (hv : ∀ l, 0 ≤ v l) (hw : ∀ l, 0 ≤ w l)
    (hv1 : ∑ l, v l = 1) (hw1 : ∀ l, w l ≤ 1) :
    0 ≤ ∑ x : Addr A.n H × Table H, v (f x) * w (g x) ∧
      ∑ x : Addr A.n H × Table H, v (f x) * w (g x) ≤ 1 := by
  refine ⟨sum_nonneg fun x _ => mul_nonneg (hv _) (hw _), ?_⟩
  calc _ ≤ ∑ x : Addr A.n H × Table H, v (f x) :=
        sum_le_sum fun x _ => mul_le_of_le_one_right (hv _) (hw1 _)
    _ ≤ ∑ l, v l := sum_comp_le_of_inj hf hv
    _ = 1 := hv1

variable {lam : ℕ}

/-- `G₁(s, t) = D̄ · emp(s)ᵀ D₁ emp(t)`. -/
def finG1 (s t : Str (FinAlph A H) lam) : ℝ := finDbar A H * pairD1 (emp s) (emp t)

/-- `G₂(s, t) = D̄ · emp(s)ᵀ D₂ emp(t)`. -/
def finG2 (s t : Str (FinAlph A H) lam) : ℝ := finDbar A H * pairD2 (emp s) (emp t)

lemma finDbar_pos (hn : 0 < A.n) : 0 < finDbar A H := by
  unfold finDbar; have := mBar_pos (H := H) hn; have := capB_ge_two (H := H); positivity

/-- **`0 ≤ G₁ ≤ D̄`.** -/
theorem finG1_bounds (hn : 0 < A.n) (hl : 0 < lam) (s t : Str (FinAlph A H) lam) :
    0 ≤ finG1 s t ∧ finG1 s t ≤ finDbar A H := by
  have hD := finDbar_pos (H := H) hn
  have h := matching_bounds (f := fun x : Addr A.n H × Table H =>
      (.inl (false, true, x.1, x.2) : FinAlph A H)) (g := fun x => .inl (true, false, x.1, x.2))
    (fun x y e => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at e; exact Prod.ext e.1 e.2)
    (emp_nonneg s) (emp_nonneg t) (emp_mass hl s) (emp_le_one hl t)
  rw [Fintype.sum_prod_type] at h
  unfold finG1 pairD1
  exact ⟨mul_nonneg hD.le h.1, by nlinarith [h.2]⟩

/-- **`0 ≤ G₂ ≤ D̄`.** -/
theorem finG2_bounds (hn : 0 < A.n) (hl : 0 < lam) (s t : Str (FinAlph A H) lam) :
    0 ≤ finG2 s t ∧ finG2 s t ≤ finDbar A H := by
  have hD := finDbar_pos (H := H) hn
  have h := matching_bounds (f := fun x : Addr A.n H × Table H =>
      (.inl (false, false, x.1, x.2) : FinAlph A H)) (g := fun x => .inl (true, true, x.1, x.2))
    (fun x y e => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at e; exact Prod.ext e.1 e.2)
    (emp_nonneg s) (emp_nonneg t) (emp_mass hl s) (emp_le_one hl t)
  rw [Fintype.sum_prod_type] at h
  unfold finG2 pairD2
  exact ⟨mul_nonneg hD.le h.1, by nlinarith [h.2]⟩

end Lemmata.SparseEquilibria.Exchange
