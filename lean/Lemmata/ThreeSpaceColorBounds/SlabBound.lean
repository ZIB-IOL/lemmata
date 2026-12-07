module

public import Lemmata.ThreeSpaceColorBounds.SharpCertificate

/-! # A 10,155-edge cutoff for the slab of transverse thickness 1/100 -/
public section
namespace Lemmata.ThreeSpaceColorBounds
open Lemmata.ThreeSpaceColoring
open scoped ENNReal

/-- A common dilation, 7617/7616, balances the two different length costs. -/
theorem rescaled_asymmetric_cost {d : ℝ} (hd : 0 ≤ d)
    (lo : 9994/10000 ≤ d^2) (hi : d ≤ 1) :
    let r := (7617/7616 : ℝ)*d
    0 < r ∧ edgeCost r < 1/10155 := by
  dsimp only
  let r := (7617/7616 : ℝ)*d
  have bound : (7*10155 : ℝ)/(7*10155+12) < r := by
    by_contra! h
    have hh := pow_le_pow_left₀ (show 0 ≤ r by dsimp [r]; positivity) h 2
    dsimp [r] at hh
    norm_num at hh
    linarith
  have hr : 0 < r := by linarith
  refine ⟨hr,?_⟩
  change edgeCost r < 1/10155
  rcases le_total r 1 with h | h
  · rw [compressed_cost hr h]
    field_simp [hr.ne']
    linarith
  · rw [stretched_cost hr h]
    field_simp [hr.ne']
    dsimp [r]
    linarith

/-- A finite unit-distance graph in the indicated nine-dimensional slab that
cannot be nine-colored certifies ten ordinary colors for three-space whenever
it has at most 10,155 edges. No finite graph is assumed to exist implicitly. -/
theorem ten_of_slab_10155 {V E : Type*} [Fintype V] [Fintype E] (p : V → NineSpace)
    (src dst : E → V) (hs : ∀ v, inSlab (p v))
    (hedge : ∀ e, dist (p (src e)) (p (dst e)) = 1) (hsize : Fintype.card E ≤ 10155)
    (hchrom : ∀ c : V → Fin 9, ∃ e, c (src e) = c (dst e)) :
    10 ≤ unitDistanceGraph.chromaticNumber := by
  classical
  let G : Drawing V E := ⟨fun v => (7617/7616 : ℝ) • project (p v),src,dst⟩
  have geom (e) : 0 < G.length e ∧ edgeCost (G.length e) < 1/10155 := by
    obtain ⟨lo,hi⟩ := projected_bounds (hs (src e)) (hs (dst e)) (hedge e)
    simpa [Drawing.length,G,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7617/7616)] using
      rescaled_asymmetric_cost dist_nonneg lo hi
  apply ten_of_weighted_certificate G (fun _ => 1) (fun _ => zero_le_one) (m := 1) _ (fun e => (geom e).1)
  · simp only [one_mul]
    obtain ⟨e,_⟩ := hchrom (fun _ => 0)
    have H := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨e,Finset.mem_univ e⟩ (fun e _ => (geom e).2)
    have hn : (Fintype.card E : ℝ) ≤ 10155 := by exact_mod_cast hsize
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
    linarith
  · intro c
    obtain ⟨e,he⟩ := hchrom c
    have H := Finset.single_le_sum (s := Finset.univ)
      (f := fun e => if c (G.src e) = c (G.dst e) then (1:ℝ) else 0)
      (fun i _ => by split <;> norm_num) (Finset.mem_univ e)
    simpa [conflictWeight,G,he] using H

end Lemmata.ThreeSpaceColorBounds
