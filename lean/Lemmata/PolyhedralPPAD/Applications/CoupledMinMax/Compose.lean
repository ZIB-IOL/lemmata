module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Constraint
public import Lemmata.PolyhedralPPAD.Complexity.PDBinCore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: end-to-end soundness from End-of-Line

Manuscript: Theorems `thm:minmax` and `thm:bounded`, composed with `thm:core`.

From `core_binary_complete` we take one rational gap `ρ₀ > 0` with `Class1At E ρ₀` and
`ClassBAt E ρ₀` for every End-of-Line instance `E`, and put `ρ = min ρ₀ 1`, `a = ρ/128`,
`q = ⌈√d⌉`. For both core classes, with the instance's actual rows (`matchRows`, `fullRows`)
turned into the BCCF constraint function `g = gOf (bandRows R a q)`:

* `thm:minmax`: for every `γ > 0`, `0 < δ ≤ 2aq`, every pair of rational witnesses whose points
  form an `(4aγqδ, δ)`-local min–max equilibrium of `γ (y−x)ᵀ M x` on `{g ≤ 0}` (with `q = 1`
  in `g`), the core decoder applied to the minimizer's witness returns an End-of-Line solution;
* `thm:bounded`: for every `(2a², a)`-local min–max equilibrium of the saturated payoff `f'` on
  `{g ≤ 0}` (constants divided by `q`), the core decoder applied to the witness rescaled by `q`
  (`scaleW qb`, for any binary `qb` with value `q`) returns an End-of-Line solution.

This is soundness of the composed reduction as mathematics plus the existing `Poly` builders
and decoders of `thm:core`. **Not proved here (encoded costs):** `Poly` builders for the
min–max instance data (the rows of `g`, the circuits for `f`, `∇f`, `f'`, `∇f'`) and the
computation of the binary `qb = ⌈√d⌉` from `E.encode`. `scaleW` itself is `Poly`
(`poly_scaleW`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval mulB bv_mulB)
open Asm OutF OutE PDBin Superstring.BitCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Generic decoding of local equilibria -/

omit [DecidableEq ι] in
lemma gapLE_of_card_zero (h : Fintype.card ι = 0) (P : Set (ι → ℝ)) (M : Matching ι)
    (x : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : GapLE P M x ρ := fun z _ => by
  simp [gain, ndot, h, hρ]

lemma setOf_gOf (R : List (ARow ι)) {a q : ℝ} (hq : 0 < q) :
    {p : (ι → ℝ) × (ι → ℝ) | gOf (bandRows R a q) p.1 p.2 ≤ 0} = sband (polyOf R) a q := by
  ext p; exact gOf_bandRows_iff hq p.1 p.2

/-- `thm:minmax` decoding: a local equilibrium on `{g ≤ 0}` has a minimizer solving the VI at
gap `ρ`. -/
theorem minmax_decode {n : ℕ} {R : List (ARow (Fin n))} (hconv : Convex ℝ (polyOf R))
    (hcube : polyOf R ⊆ cube (Fin n)) (M : Matching (Fin n)) {ρ γ δ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 128) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδq : δ ≤ 2 * (ρ / 128) * ⌈Real.sqrt n⌉₊) {x y : Fin n → ℝ}
    (heq : IsLocalMinMax (payoff γ M) {p | gOf (bandRows R (ρ / 128) 1) p.1 p.2 ≤ 0}
      (4 * (ρ / 128) * γ * ⌈Real.sqrt n⌉₊ * δ) δ x y) :
    SolvesVI (polyOf R) M ρ x := by
  rw [setOf_gOf R one_pos, sband_one] at heq
  refine ⟨heq.1.1, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · exact gapLE_of_card_zero (by simp [h0]) _ _ _ hρ.le
  · have key := @transfer_ceil (Fin n) _ (polyOf R) hconv hcube M ρ γ δ hρ hρ1 hγ hδ
    simp only [Fintype.card_fin] at key
    exact (key hn hδq heq).mono (by linarith)

/-- `thm:bounded` decoding: a `(2a², a)`-local equilibrium of `f'` on `{g ≤ 0}` (constants
divided by `q = ⌈√n⌉`) has `q x` solving the VI at gap `ρ`. -/
theorem bminmax_decode {n : ℕ} {R : List (ARow (Fin n))} (hconv : Convex ℝ (polyOf R))
    (hcube : polyOf R ⊆ cube (Fin n)) (hne : (polyOf R).Nonempty) (M : Matching (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 128) {x y : Fin n → ℝ}
    (heq : IsLocalMinMax (bpayoff (⌈Real.sqrt n⌉₊ : ℝ) M)
      {p | gOf (bandRows R (ρ / 128) (⌈Real.sqrt n⌉₊ : ℝ)) p.1 p.2 ≤ 0}
      (2 * (ρ / 128) ^ 2) (ρ / 128) x y) :
    SolvesVI (polyOf R) M ρ ((⌈Real.sqrt n⌉₊ : ℝ) • x) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    obtain ⟨z, hz⟩ := hne
    refine ⟨by rwa [Subsingleton.elim ((⌈Real.sqrt (0 : ℕ)⌉₊ : ℝ) • x) z], ?_⟩
    exact gapLE_of_card_zero (by simp) _ _ _ hρ.le
  · have hq : (0 : ℝ) < ⌈Real.sqrt n⌉₊ := by
      have : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
      exact lt_of_lt_of_le one_pos (this.trans (Nat.le_ceil _))
    rw [setOf_gOf R hq] at heq
    have key := @bounded_transfer (Fin n) _ (polyOf R) hconv hcube M ρ hρ hρ1
    simp only [Fintype.card_fin] at key
    obtain ⟨h1, h2⟩ := key hn heq
    exact ⟨h1, h2.mono (by linarith)⟩

/-! ### Rescaling a rational witness by `q` -/

/-- Multiply every numerator of a rational witness by the binary number `qb`. -/
def scaleW (qb : List Bool) (xs : List QEnt) : List QEnt :=
  xs.map fun r => ((r.1.1, mulB qb r.1.2), r.2)

lemma ptOf_scaleW (qb : List Bool) (xs : List QEnt) (n : ℕ) :
    ptOf (scaleW qb xs) n = (bv qb : ℝ) • ptOf xs n := by
  funext i
  simp only [ptOf, Pi.smul_apply, smul_eq_mul, Complexity.entry, scaleW, List.getElem?_map]
  cases xs[(i : ℕ)]? with
  | none => simp [Complexity.dflt, Complexity.qval]
  | some r =>
    simp only [Option.map_some, Option.getD_some, Complexity.qval, bv_mulB]
    split_ifs <;> push_cast <;> ring

theorem poly_scaleW : Poly (fun p : List Bool × List QEnt => scaleW p.1 p.2) := by
  unfold scaleW; fun_prop

/-! ### The soundness predicates -/

/-- An End-of-Line solution, as the list a decoder returns. -/
def EOLSol (E : EndOfLine) (l : List Bool) : Prop := ∃ s : Fin E.n → Bool, E.IsSolution s ∧ l = List.ofFn s

/-- `thm:minmax` soundness for an instance with rows `R`, matching `M`, gap `ρ` and decoder
`dec`: every local equilibrium with rational witnesses decodes to a solution. -/
def MMSound {n : ℕ} (R : List (ARow (Fin n))) (M : Matching (Fin n)) (ρ : ℝ)
    (Sol : List Bool → Prop) (dec : List QEnt → List Bool) : Prop :=
  ∀ γ δ : ℝ, 0 < γ → 0 < δ → δ ≤ 2 * (ρ / 128) * ⌈Real.sqrt n⌉₊ → ∀ xs ys : List QEnt,
    IsLocalMinMax (payoff γ M) {p | gOf (bandRows R (ρ / 128) 1) p.1 p.2 ≤ 0}
      (4 * (ρ / 128) * γ * ⌈Real.sqrt n⌉₊ * δ) δ (ptOf xs n) (ptOf ys n) → Sol (dec xs)

/-- `thm:bounded` soundness: every `(2a², a)`-local equilibrium of `f'` with rational
witnesses decodes, after rescaling the minimizer's witness by `q = ⌈√n⌉`, to a solution. -/
def BMMSound {n : ℕ} (R : List (ARow (Fin n))) (M : Matching (Fin n)) (ρ : ℝ)
    (Sol : List Bool → Prop) (dec : List QEnt → List Bool) : Prop :=
  ∀ qb : List Bool, bv qb = ⌈Real.sqrt n⌉₊ → ∀ xs ys : List QEnt,
    IsLocalMinMax (bpayoff (⌈Real.sqrt n⌉₊ : ℝ) M)
      {p | gOf (bandRows R (ρ / 128) (⌈Real.sqrt n⌉₊ : ℝ)) p.1 p.2 ≤ 0}
      (2 * (ρ / 128) ^ 2) (ρ / 128) (ptOf xs n) (ptOf ys n) → Sol (dec (scaleW qb xs))

/-- Both transfers from a VI decoder at gap `ρ₀ ≥ ρ`. -/
theorem sound_of_vi {n : ℕ} {R : List (ARow (Fin n))} (hconv : Convex ℝ (polyOf R))
    (hcube : polyOf R ⊆ cube (Fin n)) (hne : (polyOf R).Nonempty) (M : Matching (Fin n))
    {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ₀ : ρ ≤ ρ₀) {Sol : List Bool → Prop}
    {dec : List QEnt → List Bool}
    (hvi : ∀ xs, SolvesVI (polyOf R) M ρ₀ (ptOf xs n) → Sol (dec xs)) :
    MMSound R M ρ Sol dec ∧ BMMSound R M ρ Sol dec := by
  refine ⟨fun γ δ hγ hδ hδq xs ys heq => hvi xs ?_, fun qb hqb xs ys heq => hvi _ ?_⟩
  · obtain ⟨h1, h2⟩ := minmax_decode hconv hcube M hρ (by linarith) hγ hδ hδq heq
    exact ⟨h1, h2.mono hρ₀⟩
  · rw [ptOf_scaleW, hqb]
    obtain ⟨h1, h2⟩ := bminmax_decode hconv hcube hne M hρ (by linarith) heq
    exact ⟨h1, h2.mono hρ₀⟩

/-! ### The two core classes -/

lemma matchingPolytope_nonempty (A : MatchingInstance) : A.H.matchingPolytope.Nonempty := by
  refine ⟨fun e => if A.pm e then 1 else 0, fun e => by dsimp only; split_ifs <;> norm_num,
    fun v => ?_⟩
  rw [Finset.sum_boole, Finset.filter_filter]
  have h := A.pm_ok v
  have e : (univ.filter fun e => v ∈ A.H.edge e ∧ A.pm e = true)
      = univ.filter fun e => A.pm e = true ∧ v ∈ A.H.edge e := by
    ext e; simp [and_comm]
  simp only [e, h, Nat.cast_one]

lemma fullPolytope_nonempty (A : FullInstance) : A.polytope.Nonempty := by
  refine ⟨fun i => (A.x0 i : ℝ), ?_⟩
  rw [← polyOf_fullRows]
  intro r hr
  have := fullRows_strict A r hr
  have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  linarith

/-- Class (1) instances: both transfers from a VI decoder. -/
theorem match_sound (A : MatchingInstance) {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ₀ : ρ ≤ ρ₀) {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hvi : ∀ xs, SolvesVI A.H.matchingPolytope A.M ρ₀ (ptOf xs A.H.ne) → Sol (dec xs)) :
    MMSound (matchRows A.H) A.M ρ Sol dec ∧ BMMSound (matchRows A.H) A.M ρ Sol dec := by
  have hP : polyOf (matchRows A.H) = A.H.matchingPolytope := polyOf_matchRows A.H
  refine sound_of_vi (by rw [hP]; exact A.H.matchingPolytope_convex)
    (by rw [hP]; exact A.H.matchingPolytope_subset_cube)
    (by rw [hP]; exact matchingPolytope_nonempty A) A.M hρ hρ1 hρ₀ fun xs hxs => hvi xs ?_
  rwa [hP] at hxs

/-- Class (2) instances: both transfers from a VI decoder. -/
theorem full_sound (A : FullInstance) {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ₀ : ρ ≤ ρ₀) {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hvi : ∀ xs, SolvesVI A.polytope A.M ρ₀ (ptOf xs A.n) → Sol (dec xs)) :
    MMSound (fullRows A) A.M ρ Sol dec ∧ BMMSound (fullRows A) A.M ρ Sol dec := by
  have hP : polyOf (fullRows A) = A.polytope := polyOf_fullRows A
  refine sound_of_vi (by rw [hP]; exact A.polytope_convex)
    (by rw [hP]; exact A.polytope_subset_cube)
    (by rw [hP]; exact fullPolytope_nonempty A) A.M hρ hρ1 hρ₀ fun xs hxs => hvi xs ?_
  rwa [hP] at hxs

attribute [local irreducible] Asm.QE in
/-- **End-to-end soundness of `thm:minmax` and `thm:bounded` for both core classes, at one
rational gap.** `ρ ∈ (0,1]`; for every End-of-Line instance `E`: class (1) through the
renumbered matching instance and its `Poly` code `build1 E.encode`, decoder `uDecE`; class (2)
through `outF E` with binary code `hardB E.encode`, decoder `uDecF`. The constraint is the
explicit `g` of the instance's own rows. -/
theorem minmax_core_sound : ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ E : EndOfLine,
    (∃ (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne)
        (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv),
      PrefixE E πE ∧ Agree1 (build1 E.encode) ((instE E).perm πE πV) ∧
      MMSound (matchRows ((instE E).perm πE πV).H) ((instE E).perm πE πV).M ρ (EOLSol E)
        (fun xs => uDecE (E.encode, xs)) ∧
      BMMSound (matchRows ((instE E).perm πE πV).H) ((instE E).perm πE πV).M ρ (EOLSol E)
        (fun xs => uDecE (E.encode, xs))) ∧
    (PrefixF E (NumE.πF E) ∧ BAgree (hardB E.encode) (outF E) ∧
      MMSound (fullRows (outF E)) (outF E).M ρ (EOLSol E) (fun xs => uDecF (E.encode, xs)) ∧
      BMMSound (fullRows (outF E)) (outF E).M ρ (EOLSol E) (fun xs => uDecF (E.encode, xs))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ρ₀, -, hρ₀, -, h⟩ := core_binary_complete
  refine ⟨min ρ₀ 1, lt_min hρ₀ one_pos, min_le_right _ _, fun E => ⟨?_, ?_⟩⟩
  all_goals
    have hρ : (0 : ℝ) < ((min ρ₀ 1 : ℚ) : ℝ) := by exact_mod_cast lt_min hρ₀ one_pos
    have hρ1 : ((min ρ₀ 1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right ρ₀ 1
    have hρle : ((min ρ₀ 1 : ℚ) : ℝ) ≤ ρ₀ := by exact_mod_cast min_le_left ρ₀ 1
  · obtain ⟨πE, πV, hp, ha, hd⟩ := (h E).1
    obtain ⟨h1, h2⟩ := match_sound ((instE E).perm πE πV) hρ hρ1 hρle
      (Sol := EOLSol E) (dec := fun xs => uDecE (E.encode, xs)) fun xs hxs => hd xs hxs
    exact ⟨πE, πV, hp, ha, h1, h2⟩
  · obtain ⟨hp, ha, hd⟩ := (h E).2
    obtain ⟨h1, h2⟩ := full_sound (outF E) hρ hρ1 hρle
      (Sol := EOLSol E) (dec := fun xs => uDecF (E.encode, xs)) fun xs hxs => hd xs hxs
    exact ⟨hp, ha, h1, h2⟩

/-! ### The constraint promises of the constructed instances -/

/-- Class (1): `{g ≤ 0} = K'` and `g ∈ [−1,1]` on the whole cube, for `q ≥ 1`, `0 < a ≤ 1`
(`q = 1` is the band `K` of `thm:minmax`). There is no strict point: `P_H` has equality rows. -/
theorem match_constraint (A : MatchingInstance) {a q : ℝ} (hq : 1 ≤ q) (ha : 0 < a)
    (ha1 : a ≤ 1) :
    (∀ x y, gOf (bandRows (matchRows A.H) a q) x y ≤ 0 ↔ (x, y) ∈ sband A.H.matchingPolytope a q) ∧
    (∀ x y, x ∈ cube (Fin A.H.ne) → y ∈ cube (Fin A.H.ne) →
      -1 ≤ gOf (bandRows (matchRows A.H) a q) x y ∧ gOf (bandRows (matchRows A.H) a q) x y ≤ 1) := by
  have hq0 : 0 < q := by linarith
  refine ⟨fun x y => by rw [gOf_bandRows_iff hq0, polyOf_matchRows], fun x y hx hy => ?_⟩
  refine gOf_bandRows_range (by positivity) ?_ (matchRows_range A.H (matchingInstance_deg_le A) hq) hx hy
  rw [div_le_iff₀ hq0]; linarith

/-- Class (2): `{g ≤ 0} = K'`, `g ∈ [−1,1]` on the whole cube (for `ζ ≤ 2`), and the supplied
strict point `x₀` gives the strict point `(x₀/q, x₀/q)` of `K'` with `g ≤ −min(ζ/4, a)/(4q)`. -/
theorem full_constraint (A : FullInstance) (hζ : (A.ζ : ℝ) ≤ 2) {a q : ℝ} (hq : 1 ≤ q)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (∀ x y, gOf (bandRows (fullRows A) a q) x y ≤ 0 ↔ (x, y) ∈ sband A.polytope a q) ∧
    (∀ x y, x ∈ cube (Fin A.n) → y ∈ cube (Fin A.n) →
      -1 ≤ gOf (bandRows (fullRows A) a q) x y ∧ gOf (bandRows (fullRows A) a q) x y ≤ 1) ∧
    gOf (bandRows (fullRows A) a q) (q⁻¹ • fun i => (A.x0 i : ℝ)) (q⁻¹ • fun i => (A.x0 i : ℝ))
      ≤ -(min ((A.ζ : ℝ) / 4) a / (4 * q)) ∧ 0 < min ((A.ζ : ℝ) / 4) a / (4 * q) := by
  have hq0 : 0 < q := by linarith
  have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  refine ⟨fun x y => by rw [gOf_bandRows_iff hq0, polyOf_fullRows], fun x y hx hy => ?_,
    gOf_bandRows_strict hq ha ha1 (by positivity) (fullRows_strict A)⟩
  refine gOf_bandRows_range (by positivity) ?_ (fullRows_range A hζ hq) hx hy
  rw [div_le_iff₀ hq0]; linarith

/-- The class (2) instances have `ζ ≤ 1 ≤ 2`, so `full_constraint` applies to `outF E`. -/
lemma outF_zeta_le (E : EndOfLine) : ((outF E).ζ : ℝ) ≤ 2 := by
  have h := (Asm.zetaE_ok E).2
  have e : (outF E).ζ = zetaE E := rfl
  rw [e]; exact_mod_cast h.trans (by norm_num)

/-- The constraint promises of the class (2) instances `outF E`. -/
theorem outF_constraint (E : EndOfLine) {a q : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∀ x y, gOf (bandRows (fullRows (outF E)) a q) x y ≤ 0 ↔ (x, y) ∈ sband (outF E).polytope a q) ∧
    (∀ x y, x ∈ cube (Fin (outF E).n) → y ∈ cube (Fin (outF E).n) →
      -1 ≤ gOf (bandRows (fullRows (outF E)) a q) x y ∧
        gOf (bandRows (fullRows (outF E)) a q) x y ≤ 1) ∧
    gOf (bandRows (fullRows (outF E)) a q) (q⁻¹ • fun i => ((outF E).x0 i : ℝ))
        (q⁻¹ • fun i => ((outF E).x0 i : ℝ))
      ≤ -(min (((outF E).ζ : ℝ) / 4) a / (4 * q)) ∧
    0 < min (((outF E).ζ : ℝ) / 4) a / (4 * q) :=
  full_constraint (outF E) (outF_zeta_le E) hq ha ha1

end Lemmata.PolyhedralPPAD.MinMax
