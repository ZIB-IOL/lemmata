module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Statement
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.XC
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Refinements
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! From the one-column obstruction to arbitrary real extensions. The row-size
hypotheses are exactly the two inequalities on `s` used in the numerical estimates. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit Filter
open scoped Classical
noncomputable section

/-- The extension bound, also stated directly for every number of inequalities. -/
theorem near_cubic_xc : NearCubicXc := fun _ hn hl =>
  ⟨LinearLayer.extension_bound hn hl, fun _ => LinearLayer.exact_bound hn hl⟩

private abbrev OffDiag (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def padDiagonal (n : ℕ) : (OffDiag n → ℝ) →ₗ[ℝ] (Sym2 (Fin n) → ℝ) where
  toFun x e := if h : ¬e.IsDiag then x ⟨e,h⟩ else 0
  map_add' x y := by ext e; by_cases h : e.IsDiag <;> simp [h]
  map_smul' c x := by ext e; by_cases h : e.IsDiag <;> simp [h]

/-- Restoring zero diagonal coordinates is linear and costs no inequalities. -/
theorem near_cubic_matrix : NearCubicMatrix := by
  intro n hn hl Eₙ r d q A b E h P t proj
  apply (near_cubic_xc n hn hl).2 r
  let eqL : (Fin d → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    LinearMap.pi (fun i => Fintype.linearCombination ℝ (E i))
  let L := ({h} : AffineSubspace ℝ (Fin q → ℝ)).comap eqL.toAffineMap
  let f := fun i => AffineMap.const ℝ (Fin d → ℝ) (b i) -
    (Fintype.linearCombination ℝ (A i)).toAffineMap
  let π := (Fintype.linearCombination ℝ P).toAffineMap + (AffineMap.const ℝ (Fin d → ℝ) t)
  have feas : polyhedron L f = {y | (∀ i, (∑ j, y j * A i j) ≤ b i) ∧
      (∀ i, (∑ j, y j * E i j) = h i)} := by
    ext y
    change (eqL y ∈ ({h}:AffineSubspace ℝ (Fin q → ℝ)) ∧
      ∀ i, 0 ≤ b i - (Fintype.linearCombination ℝ (A i)) y) ↔ _
    simp [eqL,funext_iff,Fintype.linearCombination_apply,sub_nonneg,and_comm]
  refine ⟨d,L,f,(padDiagonal n).toAffineMap.comp π,?_⟩
  have him : (π '' polyhedron L f) = convexHull ℝ ((fun (G : SimpleGraph (Fin n)) (e : Eₙ) =>
      if e.val ∈ G.edgeSet then (1:ℝ) else 0) '' {G | G.IsTree}) := by rw [feas]; exact proj
  change (fun x => padDiagonal n (π x)) '' polyhedron L f = _
  rw [← Set.image_image (padDiagonal n) π,him,LinearMap.image_convexHull,Set.image_image,
    spanningTreePolytope]
  congr 2
  funext G e
  by_cases hh : e.IsDiag
  · simp [padDiagonal,graphIncidence,hh,G.notMem_edgeSet_of_isDiag hh]
  · simp [padDiagonal,graphIncidence,hh]

/-- For every positive `ε` and `C`, even `C n^(3-ε)` inequalities eventually do not suffice. -/
theorem near_cubic_power : NearCubicPower := by
  intro ε C hε hC
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ho : (fun x : ℝ => Real.log x ^ 7) =o[atTop] (fun x => x ^ ε) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop ((7:ℕ) : ℝ) hε
  have hs := ht.eventually (ho.def (by positivity : 0 < 1 / (C * 10^90)))
  filter_upwards [LinearLayer.exact_extensions,hs,eventually_gt_atTop 1] with n he h hn
  intro r hr
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hL := Real.log_pos hn1
  have hb : Real.log n ^ 7 ≤ 1 / (C * 10^90) * (n : ℝ) ^ ε := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hL.le 7),
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le ε)] using h
  apply lt_of_le_of_lt _ (he r hr)
  rw [Real.rpow_sub hp,Real.rpow_ofNat]
  field_simp at hb ⊢
  nlinarith

private theorem linear_scale {n s : ℕ} (hn : 0 < n) (hl : 10^4 ≤ Real.log n)
    (lo : n ≤ 16*s) (hi : 8*s ≤ n) :
    LinearLayer.Scale n s (LinearLayer.branches n) (Real.log n) := by
  have c := LinearLayer.at_log hn hl
  exact ⟨c.expL,c.big,c.klo,c.khi,lo,hi⟩

/-- Deletion is adversarial: every row tight on even one of the chosen trees is removed. -/
theorem near_cubic_residual : NearCubicResidual := fun _ _ hn hl lo hi _ hm A =>
  LinearLayer.anchor_lower (linear_scale hn hl lo hi) hm A

/-- The rank obstruction already holds on one layer, where the self-scaled bound is quadratic. -/
theorem near_cubic_layer : NearCubicLayer := by
  intro n s hn hl lo hi
  have c := linear_scale hn hl lo hi
  have : NeZero (LinearLayer.branches n) := ⟨c.kpos.ne'⟩
  have hh : 3*n ≤ 4*(Finset.univ : Finset (Fin n)).card := by simp; omega
  have hs : 2 ≤ s ∧ s < n := by have := c.fits; have := c.kpos; omega
  refine ⟨?_,?_,?_,rank_le_xc n (by omega),single_layer_selfScaled_upper n s hs.1 hs.2⟩
  · exact LinearLayer.rank_on_layouts (M := layerMatrix n s) c hh
      (fun S _ eq => ⟨⟨S,by rw [eq]; exact hs⟩,eq⟩) LinearLayer.Layout.tree (fun _ _ _ _ => rfl)
  · exact (rank_submatrix (subtourMatrix n) (fun S : Layer n s => S.val) id).1
  · exact (rank_submatrix (fullSlack n) (fun S : Subtour n => Sum.inl S) id).1

end
end Lemmata.SpanningTreeXcLowerBound
