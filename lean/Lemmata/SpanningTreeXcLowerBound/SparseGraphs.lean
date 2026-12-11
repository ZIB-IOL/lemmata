module

public import Lemmata.SpanningTreeXcLowerBound.Main
public import Lemmata.SpanningTreeXcLowerBound.Minor
public import Lemmata.SpanningTreeXcLowerBound.Crossbar
public import Lemmata.SpanningTreeXcLowerBound.Subdivision

@[expose] public section

/-!
# Extension complexity of sparse graphs with large clique minors

The complete-graph lower bound transfers without changing its constant or threshold.
When the clique minor has order at least a constant times the square root of the number
of vertices, this gives a lower bound of order `N log N`.
-/

namespace Lemmata.SpanningTreeXcLowerBound

open Lemmata.ExtendedFormulations

/-- The explicit lower bound `explicitBound t` transfers through a `K_t` minor. -/
theorem clique_minor_xc_lower_bound : CliqueMinorXcLowerBound := by
  intro V _ G t ht hG hM
  let : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have h := graph_minor_xc hG SimpleGraph.connected_top hM
  rw [graphTreePolytope_top] at h
  exact (xc_lower_bound_explicit t ht).trans h

/-- A clique minor of order at least `√(b N)`, with `b > 0` fixed and `N` the vertex count,
gives an `Ω(N log N)` lower bound on the spanning tree extension complexity. -/
theorem clique_minor_xc_n_log_n (b : ℝ) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ},
        N₀ ≤ Nat.card V → b * (Nat.card V : ℝ) ≤ (t : ℝ) ^ 2 →
        G.Connected → HasMinor G (⊤ : SimpleGraph (Fin t)) →
        (⌈c * (Nat.card V : ℝ) * Real.log (Nat.card V)⌉₊ : ℕ∞) ≤ xc (graphTreePolytope G) := by
  obtain ⟨c, hc, he⟩ := xc_lower_bound
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp he
  let T' := max T 1
  refine ⟨c * b / 4, by positivity, max 1 (max ⌈(T' : ℝ) ^ 2 / b⌉₊ ⌈1 / b ^ 2⌉₊), ?_⟩
  intro V _ G t hN hsize hG hM
  let N := Nat.card V
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (le_trans (le_max_left _ _) hN : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 : (T' : ℝ) ^ 2 / b ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans
      ((le_max_left _ _).trans (le_max_right _ _)) hN : ⌈(T' : ℝ) ^ 2 / b⌉₊ ≤ N))
  have h2 : 1 / b ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans
      ((le_max_right _ _).trans (le_max_right _ _)) hN : ⌈1 / b ^ 2⌉₊ ≤ N))
  have ht' : T' ≤ t := by
    have hs : (T' : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
      ((div_le_iff₀ hb).mp h1 |>.trans_eq (mul_comm _ _)).trans hsize
    exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp hs
  have hN4 : (N : ℝ) ≤ (t : ℝ) ^ 4 := calc
    (N : ℝ) ≤ N * (N * b ^ 2) := le_mul_of_one_le_right hNpos.le
      ((div_le_iff₀ (by positivity : 0 < b ^ 2)).mp h2)
    _ = (b * N) ^ 2 := by ring
    _ ≤ ((t : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsize 2
    _ = (t : ℝ) ^ 4 := by ring
  have hlog := Real.log_le_log hNpos hN4
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hcmp : (c * b / 4) * N * Real.log N ≤ c * (t : ℝ) ^ 2 * Real.log t := by
    have h := mul_le_mul hsize (show Real.log N / 4 ≤ Real.log t by linarith)
      (div_nonneg (Real.log_nonneg hN1) (by norm_num)) (by positivity : 0 ≤ (t : ℝ) ^ 2)
    calc
      _ = c * ((b * N) * (Real.log N / 4)) := by ring
      _ ≤ c * ((t : ℝ) ^ 2 * Real.log t) := mul_le_mul_of_nonneg_left h hc.le
      _ = _ := by ring
  let : Nonempty (Fin t) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans ht')⟩⟩
  have hm := graph_minor_xc hG SimpleGraph.connected_top hM
  rw [graphTreePolytope_top] at hm
  have hceil := Nat.ceil_mono hcmp
  exact (by exact_mod_cast hceil : (_ : ℕ∞) ≤ _).trans
    ((hT t ((le_max_left _ _).trans ht')).trans hm)

/-- The same explicit bound holds after subdividing every edge of `K_k` once. -/
theorem subdivided_clique_xc_lower_bound (k : ℕ) (hk : 2 ^ 20 ≤ k) :
    (explicitBound k : ℕ∞) ≤ xc (graphTreePolytope (subdividedClique k)) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact clique_minor_xc_lower_bound hk
    ((subdividedCliqueModel k).connected SimpleGraph.connected_top) (subdividedCliqueModel k).hasMinor

/-- The same explicit bound holds for the subcubic `k × k` crossbar. -/
theorem crossbar_xc_lower_bound (k : ℕ) (hk : 2 ^ 20 ≤ k) :
    (explicitBound k : ℕ∞) ≤ xc (graphTreePolytope (crossbar k)) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact clique_minor_xc_lower_bound hk
    ((crossbarModel k).connected SimpleGraph.connected_top) (crossbarModel k).hasMinor

private theorem family_xc_n_log_n {V : ℕ → Type} [∀ k, Finite (V k)]
    (G : ∀ k, SimpleGraph (V k)) (model : ∀ k, SpanningMinorModel (G k) (⊤ : SimpleGraph (Fin k)))
    (hN₁ : ∀ k, k ≤ Nat.card (V k)) (hN₂ : ∀ k, Nat.card (V k) ≤ 2 * k ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      (⌈c * (Nat.card (V k) : ℝ) * Real.log (Nat.card (V k))⌉₊ : ℕ∞) ≤ xc (graphTreePolytope (G k)) := by
  obtain ⟨c, hc, N₀, h⟩ := clique_minor_xc_n_log_n (1 / 2) (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with k hk
  let : Nonempty (Fin k) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hk)⟩⟩
  have hN := ((le_max_left _ _).trans hk).trans (hN₁ k)
  have hsize : (Nat.card (V k) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by exact_mod_cast hN₂ k
  exact h hN (by linarith) ((model k).connected SimpleGraph.connected_top) (model k).hasMinor

/-- The extension complexity of the once-subdivided clique is `Ω(N log N)` in its own
number of vertices `N = k + C(k,2)`. -/
theorem subdivided_clique_xc_n_log_n :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      let N := Nat.card (SubdivisionVertex k)
      (⌈c * (N : ℝ) * Real.log N⌉₊ : ℕ∞) ≤ xc (graphTreePolytope (subdividedClique k)) := by
  apply family_xc_n_log_n subdividedClique subdividedCliqueModel
  · intro k
    rw [card_subdivisionVertex]
    omega
  · intro k
    rw [card_subdivisionVertex]
    have hk : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    exact (Nat.add_le_add hk (Nat.choose_le_pow k 2)).trans_eq (by ring)

/-- The extension complexity of the crossbar is `Ω(N log N)` in its number of vertices
`N = 2k²`. -/
theorem crossbar_xc_n_log_n :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      let N := Nat.card (CrossbarVertex k)
      (⌈c * (N : ℝ) * Real.log N⌉₊ : ℕ∞) ≤ xc (graphTreePolytope (crossbar k)) := by
  apply family_xc_n_log_n crossbar crossbarModel
  · intro k
    rw [Nat.card_eq_fintype_card, card_crossbarVertex]
    have hk : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    omega
  · intro k
    rw [Nat.card_eq_fintype_card, card_crossbarVertex]

end Lemmata.SpanningTreeXcLowerBound
