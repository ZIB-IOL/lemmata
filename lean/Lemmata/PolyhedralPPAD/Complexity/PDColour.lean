module

public import Lemmata.PolyhedralPPAD.Complexity.WeakEOL
public import Lemmata.PolyhedralPPAD.Basic.VariationalInequality

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The signed primal–dual colouring and what a fully coloured top simplex gives

Membership route (direct sign colouring), first stage. For a map `F` on `[0,1]^d` colour a grid
vector `v ∈ {0,…,N}^d` by the least `i + 1` with `v_i = 0` or (`v_i < N` and `F_i(v/N) > 0`), and
by `0` if there is none (`sCol`, characterised by `SBad`). This is the `WeakFP` grid colouring of
the clipped map `z ↦ clip_{[0,1]}(z + F z)` (`bad_iff`), so it is an abstract
`WeakEOL.Colouring` (`sCol_colouring`).

From any valid top node `x` (`x.e = d`) that is fully coloured (`FC`), as every End-of-Line
solution of the door instance is (`WeakCirc.doorEOL_qDec`), the base `z = q/N` alone satisfies
`(t_i − z_i) F_i(z) ≤ C/N` for every `t ∈ [0,1]^d` (`sign_endpoint`), when `F` is bounded by `C`
and `C`-Lipschitz in the sup norm on the cube.

For the primal–dual map `F(x,y) = (g x − B Aᵀy, B(Ax − b))` on `Fin (n+m)` (`pdF`) this gives,
for every `u` with `A u ≤ b` in the cube and every `v ∈ [0,1]^m`, the cancellation bound
`(u−x)ᵀ g x + B vᵀ(Ax − b) ≤ (n+m)C/N` (`pd_endpoint`); hence the gain bound (`v = 0`,
`pd_gain`) and the row bound (`v = e_j`, `pd_row`). For a matching `g = M.apply` the constant
`C = 1 + B(n+m+1)H` is admissible when `|A_{ji}|, |b_j| ≤ H` (`pdF_bound`, `pdF_lip`), and the
gain is at least `−n` on the cube (`Gain_ge_neg`), giving `B(A_j x − b_j) ≤ (n+m)C/N + n`
(`matching_endpoint`).

The sign inequality `sign_gain` and the cancellation `dual_estimate` are adapted from
an earlier argument in `MembershipProbe.lean`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace PDColour

open WeakFP WeakEOL

section Scalar

/-- **The scalar sign inequality.** From the two vertex disjunctions at coordinate `x ∈ [0,1]`
(colour zero: `1 − x ≤ h` or `f ≤ C h`; colour `i+1`: `x ≤ h` or `−f ≤ C h`), every `t ∈ [0,1]`
has `(t − x) f ≤ C h`. -/
theorem sign_gain {x t f C h : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (hf : |f| ≤ C) (hh : 0 ≤ h)
    (h0 : 1 - x ≤ h ∨ f ≤ C * h)
    (hi : x ≤ h ∨ -f ≤ C * h) : (t - x) * f ≤ C * h := by
  have hc := (abs_nonneg f).trans hf
  obtain ⟨hl, hu⟩ := abs_le.mp hf
  by_cases he : x ≤ t
  · rcases h0 with hb | hb
    · exact (mul_le_mul_of_nonneg_left hu (by linarith)).trans (by nlinarith)
    · exact (mul_le_mul_of_nonneg_left hb (by linarith)).trans
        (mul_le_of_le_one_left (mul_nonneg hc hh) (by linarith))
  · rw [show (t - x) * f = (x - t) * (-f) by ring]
    rcases hi with hb | hb
    · exact (mul_le_mul_of_nonneg_left (show -f ≤ C by linarith) (by linarith)).trans
        (by nlinarith)
    · exact (mul_le_mul_of_nonneg_left hb (by linarith)).trans
        (mul_le_of_le_one_left (mul_nonneg hc hh) (by linarith))

end Scalar

section Colour

variable {d : ℕ}

/-- The clipped map `z ↦ clip_{[0,1]}(z + F z)`. -/
noncomputable def clipT (F : (Fin d → ℝ) → Fin d → ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i => max 0 (min 1 (z i + F z i))

variable {F : (Fin d → ℝ) → Fin d → ℝ}

lemma clipT_cube (z : Fin d → ℝ) : clipT F z ∈ cube (Fin d) := fun _ =>
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma lt_clip {a f : ℝ} (ha : 0 ≤ a) : a < max 0 (min 1 (a + f)) ↔ a < 1 ∧ 0 < f := by
  rw [lt_max_iff, lt_min_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact absurd ha (not_le.mpr h)
    · exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1, by linarith⟩

/-- A grid vector scaled to the cube: `v / N`. -/
noncomputable def sc (N : ℕ) (v : Fin d → ℕ) : Fin d → ℝ := fun i => (v i : ℝ) / N

/-- The sign condition at coordinate `i` of the grid vector `v`. -/
def SBad (F : (Fin d → ℝ) → Fin d → ℝ) (N : ℕ) (v : Fin d → ℕ) (i : Fin d) : Prop :=
  v i = 0 ∨ (v i < N ∧ 0 < F (sc N v) i)

/-- **The signed colouring**: `WeakFP`'s grid colouring of the clipped map. -/
noncomputable def sCol (F : (Fin d → ℝ) → Fin d → ℝ) (N : ℕ) : (Fin d → ℕ) → ℕ :=
  gridColour (clipT F) N

variable {N : ℕ}

/-- **The colouring rule is the sign rule** `SBad` on the grid. -/
lemma bad_iff (hN : 0 < N) (v : Fin d → ℕ) (i : Fin d) :
    Bad (clipT F) (sc N v) i ↔ SBad F N v i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ sc N v i := div_nonneg (Nat.cast_nonneg _) hN'.le
  unfold Bad SBad clipT
  rw [lt_clip h0]
  have e1 : sc N v i = 0 ↔ v i = 0 := by
    simp only [sc, div_eq_zero_iff, Nat.cast_eq_zero, hN.ne', or_false]
  have e2 : sc N v i < 1 ↔ v i < N := by
    simp only [sc]; rw [div_lt_one hN']; exact_mod_cast Iff.rfl
  rw [e1, e2]

/-- **The signed colouring is an abstract colouring of `{0,…,N}^d`.** -/
theorem sCol_colouring (hN : 0 < N) : Colouring d N (sCol F N) :=
  gridColour_colouring (fun z _ => clipT_cube z) hN

lemma sCol_eq_colour (v : Fin d → ℕ) : sCol F N v = colour (clipT F) (sc N v) := rfl

/-- Colour zero: every coordinate is positive and at `N` or has `F_i ≤ 0`. -/
lemma sCol_zero (hN : 0 < N) {v : Fin d → ℕ} (hv : ∀ i, v i ≤ N) (h : sCol F N v = 0)
    (i : Fin d) : v i ≠ 0 ∧ (v i = N ∨ F (sc N v) i ≤ 0) := by
  have hb : ¬ SBad F N v i := fun hs => colour_eq_zero_iff.mp h i ((bad_iff hN v i).mpr hs)
  simp only [SBad, not_or, not_and, not_lt] at hb
  refine ⟨hb.1, ?_⟩
  by_cases hi : v i < N
  · exact Or.inr (hb.2 hi)
  · exact Or.inl (le_antisymm (hv i) (not_lt.mp hi))

/-- Colour `i + 1`: `v_i = 0` or `F_i > 0`. -/
lemma sCol_succ (hN : 0 < N) {v : Fin d → ℕ} {i : Fin d}
    (h : sCol F N v = i.val + 1) : v i = 0 ∨ 0 < F (sc N v) i := by
  have hb := (bad_iff hN v i).mp (bad_of_colour h)
  rcases hb with h0 | ⟨_, h1⟩
  · exact Or.inl h0
  · exact Or.inr h1

/-- **Exact rule, colour zero**: no coordinate satisfies the sign condition. -/
lemma sCol_eq_zero_iff (hN : 0 < N) (v : Fin d → ℕ) :
    sCol F N v = 0 ↔ ∀ i, ¬ SBad F N v i := by
  rw [sCol_eq_colour, colour_eq_zero_iff]
  exact forall_congr' fun i => not_congr (bad_iff hN v i)

/-- **Exact rule, colour `i + 1`**: `i` is the least coordinate with the sign condition. -/
lemma sCol_eq_succ_iff (hN : 0 < N) (v : Fin d → ℕ) (i : Fin d) :
    sCol F N v = i.val + 1 ↔ SBad F N v i ∧ ∀ j < i, ¬ SBad F N v j := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := colour_spec h
    exact ⟨(bad_iff hN v i).mp h1, fun j hj => (not_congr (bad_iff hN v j)).mp (h2 j hj)⟩
  · rintro ⟨h1, h2⟩
    have hpos : 0 < sCol F N v := Nat.pos_of_ne_zero fun h0 =>
      (sCol_eq_zero_iff hN v).mp h0 i h1
    obtain ⟨k, hk⟩ := exists_of_colour_pos hpos
    obtain ⟨hk1, hk2⟩ := colour_spec hk
    replace hk1 := (bad_iff hN v k).mp hk1
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact absurd hk1 (h2 k hki)
    · exact hk
    · exact absurd ((bad_iff hN v i).mpr h1) (hk2 i hik)

end Colour

section Endpoint

variable {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {N : ℕ} {C : ℝ}

/-- `F` is bounded by `C` on the cube. -/
def Bdd (F : (Fin d → ℝ) → Fin d → ℝ) (C : ℝ) : Prop :=
  ∀ z ∈ cube (Fin d), ∀ i, |F z i| ≤ C

/-- `F` is `C`-Lipschitz on the cube in the sup norm, coordinatewise. -/
def Lip (F : (Fin d → ℝ) → Fin d → ℝ) (C : ℝ) : Prop :=
  ∀ a ∈ cube (Fin d), ∀ b ∈ cube (Fin d), ∀ δ : ℝ, SupLE (a - b) δ → ∀ i, |F a i - F b i| ≤ C * δ

lemma sc_vert (x : Node d) (k : ℕ) : sc N (vert x k) = vtx N x.q x.π k := vert_vtx x k

lemma sc_base (x : Node d) : sc N x.q = vtx N x.q x.π 0 := by
  funext i; simp [sc, vtx]

lemma base_cube {x : Node d} (hx : Valid N x) (he : x.e = d) : sc N x.q ∈ cube (Fin d) := by
  have hq : ∀ i, x.q i < N := fun i => hx.q_lt i (by rw [he]; exact i.isLt)
  rw [sc_base]; exact vtx_cube hq _ 0

/-- **What a fully coloured top simplex gives.** For a valid node `x` with `x.e = d` and all
colours `0,…,d` of `sCol F N` at its vertices, its base `z = q/N` satisfies
`(t_i − z_i) F_i(z) ≤ C/N` for every `t ∈ [0,1]^d`. -/
theorem sign_endpoint (hN : 0 < N) (hb : Bdd F C) (hl : Lip F C) {x : Node d}
    (hx : Valid N x) (he : x.e = d) (hfc : FC (sCol F N) x) :
    ∀ t ∈ cube (Fin d), ∀ i, (t i - sc N x.q i) * F (sc N x.q) i ≤ C * (1 / N) := by
  intro t ht i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : ∀ i, x.q i < N := fun i => hx.q_lt i (by rw [he]; exact i.isLt)
  have hz := base_cube hx he
  -- the vertices lie on the grid, in the cube and within `1/N` of the base
  have hvle : ∀ k ≤ x.e, ∀ i, vert x k i ≤ N := fun k hk => hx.vert_le hk
  have hvc : ∀ k, sc N (vert x k) ∈ cube (Fin d) := fun k => by
    rw [sc_vert]; exact vtx_cube hq _ k
  have hnear : ∀ k, SupLE (sc N (vert x k) - sc N x.q) (1 / N) := fun k => by
    rw [sc_vert, sc_base]; exact vtx_near hN _ _ k 0
  have hFn : ∀ k, |F (sc N (vert x k)) i - F (sc N x.q) i| ≤ C * (1 / N) := fun k =>
    hl _ (hvc k) _ hz _ (hnear k) i
  have hvq : ∀ k, x.q i ≤ vert x k i ∧ vert x k i ≤ x.q i + 1 := fun k => by
    simp only [vert]; split_ifs <;> omega
  -- colour zero
  obtain ⟨k0, hk0, hc0⟩ := hfc 0 (Nat.zero_le _)
  have h0 : 1 - sc N x.q i ≤ 1 / N ∨ F (sc N x.q) i ≤ C * (1 / N) := by
    rcases (sCol_zero hN (hvle k0 hk0) hc0 i).2 with hN0 | hF0
    · left
      have : N ≤ x.q i + 1 := hN0 ▸ (hvq k0).2
      have : (N : ℝ) ≤ x.q i + 1 := by exact_mod_cast this
      simp only [sc]
      rw [one_sub_div hN'.ne', div_le_div_iff_of_pos_right hN']; linarith
    · right; have := (abs_le.mp (hFn k0)).1; linarith
  -- colour `i + 1`
  obtain ⟨k1, hk1, hc1⟩ := hfc (i.val + 1) (by rw [he]; exact i.isLt)
  have h1 : sc N x.q i ≤ 1 / N ∨ -F (sc N x.q) i ≤ C * (1 / N) := by
    rcases sCol_succ hN hc1 with hv0 | hF1
    · left
      have : x.q i = 0 := by have := (hvq k1).1; omega
      simp only [sc, this, Nat.cast_zero, zero_div]; positivity
    · right; have := (abs_le.mp (hFn k1)).2; linarith
  exact sign_gain (hz i) (ht i) (hb _ hz i) (by positivity) h0 h1

/-- Summed over coordinates: `(t − z)ᵀ F(z) ≤ d C / N`. -/
theorem sign_endpoint_sum (hN : 0 < N) (hb : Bdd F C) (hl : Lip F C) {x : Node d}
    (hx : Valid N x) (he : x.e = d) (hfc : FC (sCol F N) x) (t : Fin d → ℝ)
    (ht : t ∈ cube (Fin d)) :
    dot (t - sc N x.q) (F (sc N x.q)) ≤ d * (C * (1 / N)) := by
  unfold dot
  calc ∑ i, (t - sc N x.q) i * F (sc N x.q) i ≤ ∑ _i : Fin d, C * (1 / N) :=
        sum_le_sum fun i _ => sign_endpoint hN hb hl hx he hfc t ht i
    _ = d * (C * (1 / N)) := by simp

end Endpoint

section PrimalDual

variable {n m : ℕ}

/-- `A x`, rows `A j`. -/
def rows (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ := fun j => dot (A j) x

/-- `Aᵀ y`. -/
def transRows (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ := fun i => ∑ j, A j i * y j

theorem adj (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    dot x (transRows A y) = dot y (rows A x) := by
  simp only [dot, transRows, rows, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- **Cancellation.** If `y ≥ 0` and `A u ≤ b`, the Lagrangian estimate at `(u, v)` gives the
gain plus `B vᵀ(Ax − b)`. -/
theorem dual_estimate (A : Fin m → Fin n → ℝ) (b y v : Fin m → ℝ) (x u g : Fin n → ℝ) {B E : ℝ}
    (hB : 0 ≤ B) (hy : y ∈ cube (Fin m)) (hu : ∀ j, rows A u j ≤ b j)
    (h : dot (u - x) (g - B • transRows A y) + dot (v - y) (B • (rows A x - b)) ≤ E) :
    dot (u - x) g + B * dot v (rows A x - b) ≤ E := by
  have hnon : dot y (rows A u - b) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hy j).1 (sub_nonpos.mpr (hu j))
  rw [dot_sub_right, dot_smul_right, dot_sub_left u x (transRows A y), adj, adj,
      dot_smul_right, dot_sub_left v] at h
  rw [dot_sub_right] at hnon
  rw [dot_sub_right y] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos hB hnon]

/-- The primal block of a vector on `Fin (n + m)`. -/
def xP (z : Fin (n + m) → ℝ) : Fin n → ℝ := fun i => z (Fin.castAdd m i)

/-- The dual block. -/
def yD (z : Fin (n + m) → ℝ) : Fin m → ℝ := fun j => z (Fin.natAdd n j)

/-- **The primal–dual map** `F(x,y) = (g x − B Aᵀy, B(Ax − b))`. -/
noncomputable def pdF (g : (Fin n → ℝ) → Fin n → ℝ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (B : ℝ) (z : Fin (n + m) → ℝ) : Fin (n + m) → ℝ :=
  Fin.append (g (xP z) - B • transRows A (yD z)) (B • (rows A (xP z) - b))

lemma dot_split (a c : Fin (n + m) → ℝ) : dot a c = dot (xP a) (xP c) + dot (yD a) (yD c) := by
  simp only [dot, xP, yD, Fin.sum_univ_add]

lemma xP_append (u : Fin n → ℝ) (v : Fin m → ℝ) : xP (Fin.append u v) = u := by
  funext i; simp [xP]

lemma yD_append (u : Fin n → ℝ) (v : Fin m → ℝ) : yD (Fin.append u v) = v := by
  funext j; simp [yD]

lemma append_cube {u : Fin n → ℝ} {v : Fin m → ℝ} (hu : u ∈ cube (Fin n))
    (hv : v ∈ cube (Fin m)) : Fin.append u v ∈ cube (Fin (n + m)) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa using hu i
  · simpa using hv j

lemma xP_cube {z : Fin (n + m) → ℝ} (hz : z ∈ cube (Fin (n + m))) : xP z ∈ cube (Fin n) :=
  fun _ => hz _

lemma yD_cube {z : Fin (n + m) → ℝ} (hz : z ∈ cube (Fin (n + m))) : yD z ∈ cube (Fin m) :=
  fun _ => hz _

/-- The Lagrangian pairing splits into the primal and dual blocks. -/
lemma pdF_pair (g : (Fin n → ℝ) → Fin n → ℝ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (B : ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (z : Fin (n + m) → ℝ) :
    dot (Fin.append u v - z) (pdF g A b B z) =
      dot (u - xP z) (g (xP z) - B • transRows A (yD z)) +
        dot (v - yD z) (B • (rows A (xP z) - b)) := by
  rw [dot_split]
  congr 1
  · congr 1; funext i; simp [xP]
    · funext i; simp [xP, pdF]
  · congr 1; funext j; simp [yD]
    · funext j; simp [yD, pdF]

variable {g : (Fin n → ℝ) → Fin n → ℝ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ} {B : ℝ}
  {N : ℕ} {C : ℝ}

/-- **Endpoint of the primal–dual colouring.** For every valid fully coloured top node `x`, with
`(x̄, ȳ) = q/N`, every `u` in the cube with `A u ≤ b` and every `v ∈ [0,1]^m`:
`(u − x̄)ᵀ g x̄ + B vᵀ(A x̄ − b) ≤ (n+m) C / N`. -/
theorem pd_endpoint (hB : 0 ≤ B) (hN : 0 < N) (hb : Bdd (pdF g A b B) C)
    (hl : Lip (pdF g A b B) C) {x : Node (n + m)} (hx : Valid N x) (he : x.e = n + m)
    (hfc : FC (sCol (pdF g A b B) N) x) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    (hA : ∀ j, rows A u j ≤ b j) {v : Fin m → ℝ} (hv : v ∈ cube (Fin m)) :
    dot (u - xP (sc N x.q)) (g (xP (sc N x.q))) + B * dot v (rows A (xP (sc N x.q)) - b) ≤
      (n + m : ℕ) * (C * (1 / N)) := by
  have h := sign_endpoint_sum hN hb hl hx he hfc _ (append_cube hu hv)
  rw [pdF_pair] at h
  exact dual_estimate A b _ v _ u _ hB (yD_cube (base_cube hx he)) hA h

/-- **Gain bound** (`v = 0`). -/
theorem pd_gain (hB : 0 ≤ B) (hN : 0 < N) (hb : Bdd (pdF g A b B) C)
    (hl : Lip (pdF g A b B) C) {x : Node (n + m)} (hx : Valid N x) (he : x.e = n + m)
    (hfc : FC (sCol (pdF g A b B) N) x) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    (hA : ∀ j, rows A u j ≤ b j) :
    dot (u - xP (sc N x.q)) (g (xP (sc N x.q))) ≤ (n + m : ℕ) * (C * (1 / N)) := by
  have h := pd_endpoint hB hN hb hl hx he hfc hu hA (v := 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  simpa [dot] using h

lemma dot_single (j : Fin m) (r : Fin m → ℝ) : dot (Pi.single j 1) r = r j := by
  simp [dot, Pi.single_apply]

/-- **Row bound** (`v = e_j`): `(u − x̄)ᵀ g x̄ + B (A_j x̄ − b_j) ≤ (n+m) C / N`. -/
theorem pd_row (hB : 0 ≤ B) (hN : 0 < N) (hb : Bdd (pdF g A b B) C)
    (hl : Lip (pdF g A b B) C) {x : Node (n + m)} (hx : Valid N x) (he : x.e = n + m)
    (hfc : FC (sCol (pdF g A b B) N) x) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    (hA : ∀ j, rows A u j ≤ b j) (j : Fin m) :
    dot (u - xP (sc N x.q)) (g (xP (sc N x.q))) + B * (rows A (xP (sc N x.q)) j - b j) ≤
      (n + m : ℕ) * (C * (1 / N)) := by
  have hv : (Pi.single j 1 : Fin m → ℝ) ∈ cube (Fin m) := fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h := pd_endpoint hB hN hb hl hx he hfc hu hA hv
  rwa [dot_single, Pi.sub_apply] at h

end PrimalDual

section Constants

variable {n m : ℕ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ} {B H : ℝ}

lemma abs_sum_le_card {κ : Type*} [Fintype κ] (f : κ → ℝ) {c : ℝ} (h : ∀ k, |f k| ≤ c) :
    |∑ k, f k| ≤ Fintype.card κ * c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h k).trans (by simp))

lemma abs_transRows (hA : ∀ j i, |A j i| ≤ H) {y : Fin m → ℝ} {δ : ℝ} (hy : ∀ j, |y j| ≤ δ)
    (i : Fin n) : |transRows A y i| ≤ m * (H * δ) := by
  have := abs_sum_le_card (fun j => A j i * y j) (c := H * δ) fun j => by
    rw [abs_mul]; exact mul_le_mul (hA j i) (hy j) (abs_nonneg _) ((abs_nonneg _).trans (hA j i))
  simpa [transRows] using this

lemma abs_rows (hA : ∀ j i, |A j i| ≤ H) {x : Fin n → ℝ} {δ : ℝ} (hx : ∀ i, |x i| ≤ δ)
    (j : Fin m) : |rows A x j| ≤ n * (H * δ) := by
  have := abs_sum_le_card (fun i => A j i * x i) (c := H * δ) fun i => by
    rw [abs_mul]; exact mul_le_mul (hA j i) (hx i) (abs_nonneg _) ((abs_nonneg _).trans (hA j i))
  simpa [rows, dot] using this

lemma transRows_sub (y y' : Fin m → ℝ) : transRows A y - transRows A y' = transRows A (y - y') := by
  funext i; simp [transRows, mul_sub, sum_sub_distrib]

lemma rows_sub (x x' : Fin n → ℝ) : rows A x - rows A x' = rows A (x - x') := by
  funext j; simp [rows, dot, mul_sub, sum_sub_distrib]

lemma pdF_castAdd (g : (Fin n → ℝ) → Fin n → ℝ) (z : Fin (n + m) → ℝ) (i : Fin n) :
    pdF g A b B z (Fin.castAdd m i) = g (xP z) i - B * transRows A (yD z) i := by
  simp [pdF]

lemma pdF_natAdd (g : (Fin n → ℝ) → Fin n → ℝ) (z : Fin (n + m) → ℝ) (j : Fin m) :
    pdF g A b B z (Fin.natAdd n j) = B * (rows A (xP z) j - b j) := by
  simp [pdF]

lemma cube_abs {κ : Type*} {z : κ → ℝ} (hz : z ∈ cube κ) (k : κ) : |z k| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hz k).1], (hz k).2⟩

/-- **Bound** `C ≥ 1 + B(n+m+1)H` for a map `g` bounded by `1` on the cube. -/
theorem pdF_bound {g : (Fin n → ℝ) → Fin n → ℝ} (hg : ∀ x ∈ cube (Fin n), ∀ i, |g x i| ≤ 1)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hA : ∀ j i, |A j i| ≤ H) (hbH : ∀ j, |b j| ≤ H) {C : ℝ}
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C) : Bdd (pdF g A b B) C := by
  intro z hz k
  push_cast at hC
  have hnm : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [pdF_castAdd]
    have h1 := hg _ (xP_cube hz) i
    have h2 := abs_transRows hA (fun j => cube_abs (yD_cube hz) j) i
    have h3 : |B * transRows A (yD z) i| ≤ B * (m * (H * 1)) := by
      rw [abs_mul, abs_of_nonneg hB]; exact mul_le_mul_of_nonneg_left h2 hB
    have h4 : B * (m * (H * 1)) ≤ B * ((n + m + 1) * H) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hB
    calc _ ≤ |g (xP z) i| + |B * transRows A (yD z) i| := abs_sub _ _
      _ ≤ C := by linarith
  · rw [pdF_natAdd, abs_mul, abs_of_nonneg hB]
    have h1 := abs_rows hA (fun i => cube_abs (xP_cube hz) i) j
    have h2 : |rows A (xP z) j - b j| ≤ (n + m + 1) * H := by
      calc _ ≤ |rows A (xP z) j| + |b j| := abs_sub _ _
        _ ≤ (n + m + 1) * H := by nlinarith [hbH j]
    nlinarith [mul_le_mul_of_nonneg_left h2 hB]

/-- **Lipschitz constant** `C ≥ 1 + B(n+m+1)H` for a `1`-Lipschitz `g`. -/
theorem pdF_lip {g : (Fin n → ℝ) → Fin n → ℝ}
    (hg : ∀ a ∈ cube (Fin n), ∀ c ∈ cube (Fin n), ∀ δ : ℝ, SupLE (a - c) δ →
      ∀ i, |g a i - g c i| ≤ δ)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hA : ∀ j i, |A j i| ≤ H) {C : ℝ}
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C) : Lip (pdF g A b B) C := by
  intro a ha c hc δ hδ k
  push_cast at hC
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ k)
  have hnm : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [pdF_castAdd, pdF_castAdd]
    have h1 := hg _ (xP_cube ha) _ (xP_cube hc) δ (fun i => hδ _) i
    have h2 := abs_transRows hA (y := yD a - yD c) (δ := δ) (fun j => hδ _) i
    rw [← transRows_sub, Pi.sub_apply] at h2
    have h3 : |B * (transRows A (yD a) i - transRows A (yD c) i)| ≤ B * (m * (H * δ)) := by
      rw [abs_mul, abs_of_nonneg hB]; exact mul_le_mul_of_nonneg_left h2 hB
    have h4 : B * (m * (H * δ)) ≤ B * ((n + m + 1) * H) * δ := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hB; nlinarith [mul_nonneg hH hδ0]
    have e : g (xP a) i - B * transRows A (yD a) i - (g (xP c) i - B * transRows A (yD c) i) =
        (g (xP a) i - g (xP c) i) - B * (transRows A (yD a) i - transRows A (yD c) i) := by ring
    rw [e]
    calc _ ≤ |g (xP a) i - g (xP c) i| + |B * (transRows A (yD a) i - transRows A (yD c) i)| :=
          abs_sub _ _
      _ ≤ C * δ := by nlinarith
  · rw [pdF_natAdd, pdF_natAdd, ← mul_sub, abs_mul, abs_of_nonneg hB,
      show rows A (xP a) j - b j - (rows A (xP c) j - b j) = (rows A (xP a) - rows A (xP c)) j by
        simp, rows_sub]
    have h1 := abs_rows hA (x := xP a - xP c) (δ := δ) (fun i => hδ _) j
    have h2 : B * (n * (H * δ)) ≤ B * ((n + m + 1) * H) * δ := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hB; nlinarith [mul_nonneg hH hδ0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hB]

/-- A matching is bounded by `1` on the cube. -/
lemma matching_bound {M : Matching (Fin n)} (x : Fin n → ℝ) (hx : x ∈ cube (Fin n)) (i : Fin n) :
    |M.apply x i| ≤ 1 := cube_abs (M.apply_mem_cube hx) i

/-- A matching is `1`-Lipschitz in the sup norm. -/
lemma matching_lip (M : Matching (Fin n)) (a c : Fin n → ℝ) (δ : ℝ) (h : SupLE (a - c) δ)
    (i : Fin n) : |M.apply a i - M.apply c i| ≤ δ := by
  unfold Matching.apply
  rcases hs : M.src i with _ | j
  · simp only [sub_self, abs_zero]; exact (abs_nonneg _).trans (h i)
  · exact h j

/-- On the cube every gain is at least `−n`. -/
lemma Gain_ge_neg (M : Matching (Fin n)) {x u : Fin n → ℝ} (hx : x ∈ cube (Fin n))
    (hu : u ∈ cube (Fin n)) : -(n : ℝ) ≤ Gain M x u := by
  have h : |Gain M x u| ≤ n * 1 := by
    have := abs_sum_le_card (fun i => (u - x) i * M.apply x i) (c := 1) fun i => by
      rw [abs_mul]
      have h1 : |(u - x) i| ≤ 1 := by
        simp only [Pi.sub_apply]; rw [abs_le]
        constructor <;> linarith [(hx i).1, (hx i).2, (hu i).1, (hu i).2]
      exact (mul_le_mul h1 (matching_bound x hx i) (abs_nonneg _) zero_le_one).trans (by norm_num)
    simpa [Gain, dot] using this
  linarith [(abs_le.mp h).1]

/-- **The matching specialization.** For `g = M.apply`, `|A_{ji}|, |b_j| ≤ H`, `B ≥ 0` and
`C ≥ 1 + B(n+m+1)H`, every valid fully coloured top node gives, with `x̄` the primal block of
`q/N`: `x̄ ∈ [0,1]^n`, the gain bound `Gain M x̄ u ≤ (n+m)C/N` against every feasible `u` in the
cube, and, if some such `u` exists, the row bounds `B (A_j x̄ − b_j) ≤ (n+m)C/N + n`. -/
theorem matching_endpoint (M : Matching (Fin n)) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hA : ∀ j i, |A j i| ≤ H) (hbH : ∀ j, |b j| ≤ H) {C : ℝ}
    (hC : 1 + B * ((n + m + 1 : ℕ) * H) ≤ C) {N : ℕ} (hN : 0 < N) {x : Node (n + m)}
    (hx : Valid N x) (he : x.e = n + m) (hfc : FC (sCol (pdF M.apply A b B) N) x) :
    xP (sc N x.q) ∈ cube (Fin n) ∧
    (∀ u ∈ cube (Fin n), (∀ j, rows A u j ≤ b j) →
      Gain M (xP (sc N x.q)) u ≤ (n + m : ℕ) * (C * (1 / N))) ∧
    (∀ u ∈ cube (Fin n), (∀ j, rows A u j ≤ b j) → ∀ j,
      B * (rows A (xP (sc N x.q)) j - b j) ≤ (n + m : ℕ) * (C * (1 / N)) + n) := by
  have hb := pdF_bound (g := M.apply) (fun x hx i => matching_bound x hx i) hB hH hA hbH hC
  have hl := pdF_lip (g := M.apply) (b := b) (fun a _ c _ δ h i => matching_lip M a c δ h i)
    hB hH hA hC
  have hxc := xP_cube (base_cube hx he)
  refine ⟨hxc, fun u hu hAu => pd_gain hB hN hb hl hx he hfc hu hAu, fun u hu hAu j => ?_⟩
  have h1 := pd_row hB hN hb hl hx he hfc hu hAu j
  have h2 := Gain_ge_neg M hxc hu
  unfold Gain at h2
  linarith

end Constants

end PDColour
end Lemmata.PolyhedralPPAD
