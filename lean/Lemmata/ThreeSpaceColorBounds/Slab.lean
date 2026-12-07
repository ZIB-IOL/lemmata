module

public import Lemmata.ThreeSpaceColorBounds.Placements

/-! Project a finite unit-distance graph in a slab of transverse thickness 1/100.
A common dilation improves the edge budget to 6,664. -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring Set
open scoped ENNReal
noncomputable section

abbrev NineSpace := EuclideanSpace ℝ (Fin 3 ⊕ Fin 6)

def project (x : NineSpace) : Space := WithLp.toLp 2 fun i => x (.inl i)

def inSlab (x : NineSpace) : Prop := ∀ j : Fin 6, x (.inr j) ∈ Icc 0 (1/100 : ℝ)

theorem projected_bounds {x y : NineSpace} (hx : inSlab x) (hy : inSlab y)
    (hu : dist x y = 1) : 9994/10000 ≤ dist (project x) (project y)^2 ∧
      dist (project x) (project y) ≤ 1 := by
  let t (j : Fin 6) := dist (x (.inr j)) (y (.inr j))^2
  have split : dist x y ^ 2 = dist (project x) (project y)^2 + ∑ j, t j := by
    simp only [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type, t, project]
  have low : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound (j : Fin 6) : t j ≤ (1/100 : ℝ)^2 := by
    have hb : dist (x (.inr j)) (y (.inr j)) ≤ 1/100 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hx j).1,(hx j).2,(hy j).1,(hy j).2]
    exact pow_le_pow_left₀ dist_nonneg hb _
  have hi := Finset.sum_le_sum (s := Finset.univ) fun j _ => bound j
  norm_num at hi
  rw [hu] at split
  constructor <;> nlinarith [show 0 ≤ dist (project x) (project y) from dist_nonneg]

/-- A rational dilation works for the entire interval, including both endpoints. -/
theorem rescaled_edge_cost {d : ℝ} (hd : 0 ≤ d) (lo : 9994/10000 ≤ d^2) (hi : d ≤ 1) :
    let r := (6665/6664 : ℝ) * d
    0 < r ∧ |r - 1| / r < 1/6664 := by
  dsimp only
  have hmin : (6664:ℝ)^2/6665^2 < d := by
    by_contra! h
    have h' := pow_le_pow_left₀ hd h 2
    norm_num at h'
    linarith
  have hr : 0 < (6665/6664 : ℝ)*d := by linarith
  refine ⟨hr, (div_lt_iff₀ hr).mpr (abs_lt.mpr ⟨?_,?_⟩)⟩ <;> linarith

/-- Finite weighted relative-error certificate in ordinary three-dimensional space. -/
theorem ten_of_drawing {V E : Type*} [Fintype V] [Fintype E] (G : Drawing V E)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℝ} (hm : 0 ≤ m)
    (hmin : ∀ c : V → Fin 9, m ≤ conflictWeight G w c) (hd : ∀ e, 0 < G.length e)
    (budget : ∑ e, w e * (|G.length e-1| / G.length e) < m) :
    10 ≤ unitDistanceGraph.chromaticNumber := by
  change (9 : ℕ∞) + 1 ≤ _
  apply (ENat.add_one_le_iff (ENat.natCast_ne_top 9)).2
  apply lt_of_not_ge
  intro hχ
  obtain ⟨c, hc⟩ := unitDistanceGraph_colorable_iff.mp
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hχ)
  exact (not_lt_of_ge (drawing_bound G w hw hm hmin hd c hc)) budget

/-- The drawing, endpoints, and unit edges are included as hypotheses. Mere
existence of some finite ten-chromatic graph in the slab does not give the edge bound. -/
theorem ten_of_slab_6664 {V E : Type*} [Fintype V] [Fintype E] (p : V → NineSpace)
    (src dst : E → V) (hs : ∀ v, inSlab (p v))
    (hedge : ∀ e, dist (p (src e)) (p (dst e)) = 1) (hsize : Fintype.card E ≤ 6664)
    (hchrom : ∀ c : V → Fin 9, ∃ e, c (src e) = c (dst e)) :
    10 ≤ unitDistanceGraph.chromaticNumber := by
  classical
  let G : Drawing V E := ⟨fun v => (6665/6664 : ℝ) • project (p v), src, dst⟩
  have geom (e) : 0 < G.length e ∧ |G.length e - 1| / G.length e < 1/6664 := by
    obtain ⟨lo, hi⟩ := projected_bounds (hs (src e)) (hs (dst e)) (hedge e)
    simpa [Drawing.length, G, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6665/6664)] using
      rescaled_edge_cost dist_nonneg lo hi
  apply ten_of_drawing G (fun _ => 1) (fun _ => zero_le_one) (m := 1) zero_le_one _ (fun e => (geom e).1)
  · simp only [one_mul]
    obtain ⟨e, _⟩ := hchrom (fun _ => 0)
    have hb := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨e, Finset.mem_univ e⟩
      (fun e _ => (geom e).2)
    have hn : (Fintype.card E : ℝ) ≤ 6664 := by exact_mod_cast hsize
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    linarith
  · intro c
    obtain ⟨e, he⟩ := hchrom c
    have hsingle := Finset.single_le_sum (s := Finset.univ)
      (f := fun e => if c (G.src e) = c (G.dst e) then (1:ℝ) else 0)
      (fun i _ => by split <;> norm_num) (Finset.mem_univ e)
    simpa [conflictWeight, G, he] using hsingle

/-- The 5,711-edge implication from the written note. -/
theorem ten_of_slab_5711 {V E : Type*} [Fintype V] [Fintype E] (p : V → NineSpace)
    (src dst : E → V) (hs : ∀ v, inSlab (p v))
    (hedge : ∀ e, dist (p (src e)) (p (dst e)) = 1) (hsize : Fintype.card E ≤ 5711)
    (hchrom : ∀ c : V → Fin 9, ∃ e, c (src e) = c (dst e)) :
    10 ≤ unitDistanceGraph.chromaticNumber :=
  ten_of_slab_6664 p src dst hs hedge (by omega) hchrom

end
end Lemmata.ThreeSpaceColorBounds
