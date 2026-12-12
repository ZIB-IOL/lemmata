module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Results
public import Lemmata.SpanningTreeXcLowerBound.Minor

@[expose] public section

/-! Transfer the numerical bound to the same graph minors and sparse examples as the
original support bound. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations

/-- The lower bound uses the order of the clique minor, with no change in constants. -/
theorem near_cubic_clique_minor : NearCubicCliqueMinor := by
  intro V _ G t ht hl hG hM
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have h := graph_minor_xc hG SimpleGraph.connected_top hM
  rw [graphTreePolytope_top] at h
  exact (near_cubic_xc t ht hl).1.trans h

/-- In particular, use the row/column branch sets and the subdivision model. -/
theorem near_cubic_sparse : NearCubicSparse := by
  intro k hk hl
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨near_cubic_clique_minor hk hl ((crossbarModel k).connected SimpleGraph.connected_top)
           (crossbarModel k).hasMinor,
         near_cubic_clique_minor hk hl ((subdividedCliqueModel k).connected SimpleGraph.connected_top)
           (subdividedCliqueModel k).hasMinor⟩

/-- A square-root clique minor gives a near-three-halves bound in the host's vertex count. -/
theorem near_cubic_sqrt_minor : NearCubicSqrtMinor := by
  intro b hb
  refine ⟨⌈(Real.exp (10^4) / b)^2⌉₊, ?_⟩
  intro V _ G t N hN hsize hG hM
  have hsq : (Real.exp (10^4) / b)^2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hge : Real.exp (10^4) ≤ t :=
    ((div_le_iff₀ hb).mp (Real.le_sqrt_of_sq_le hsq)).trans ((mul_comm _ _).le.trans hsize)
  have ht : 0 < (t : ℝ) := (Real.exp_pos _).trans_le hge
  have ht' : 0 < t := by exact_mod_cast ht
  have hl := (Real.le_log_iff_exp_le ht).2 hge
  let : Nonempty (Fin t) := ⟨⟨0, ht'⟩⟩
  obtain ⟨M⟩ := hM.nonempty_spanningModel hG
  have hsurj : Function.Surjective M.vertexMap := by
    intro w
    obtain ⟨v⟩ := (M.fiber_connected w).nonempty
    exact ⟨v.val,v.property⟩
  have hle : t ≤ N := by simpa [N] using Nat.card_le_card_of_surjective M.vertexMap hsurj
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N by exact_mod_cast hle)
  have hpos : 0 < Real.log t := by linarith
  have hc : b^3 * N * Real.sqrt N ≤ (t:ℝ)^3 := calc
    _ = (b * Real.sqrt N)^3 := by
      rw [mul_pow, pow_succ (Real.sqrt N) 2, Real.sq_sqrt (Nat.cast_nonneg N), mul_assoc]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hsize _
  have hbnd : b^3 * N * Real.sqrt N / (10^90 * (Real.log N)^7) ≤
      (t : ℝ)^3 / (10^90 * (Real.log t)^7) := by
    exact div_le_div₀ (by positivity) hc (by positivity) (by gcongr)
  exact le_trans (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right (Nat.floor_mono hbnd) 1))
    (near_cubic_clique_minor ht' hl hG hM)

end Lemmata.SpanningTreeXcLowerBound
