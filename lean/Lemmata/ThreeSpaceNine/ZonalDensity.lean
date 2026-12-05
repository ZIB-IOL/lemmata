module

public import Lemmata.ThreeSpaceColoring.SphericalSections
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set Polynomial
open scoped RealInnerProductSpace

/-- Scalar interpolation writes a product of two powers as a linear
combination of powers of sums. The weights do not depend on either input. -/
private theorem product_polarization (n m : ℕ) :
    ∃ c : ℕ → ℝ, ∀ a b : ℝ, a^n*b^m =
      ∑ i ∈ Finset.range (n+m+1), c i * (a+(i:ℝ)*b)^(n+m) := by
  let d := n+m
  let S := Finset.range (d+1)
  let v (i : ℕ) := (i:ℝ)
  let w (i : ℕ) := (Lagrange.basis S v i).coeff m
  have hc : (d.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show m ≤ d by dsimp [d]; omega)).ne'
  refine ⟨fun i => w i / (d.choose m),fun a b => ?_⟩
  let k (i : ℕ) : ℝ := d.choose i * a^(d-i) * b^i
  let P : ℝ[X] := ∑ i ∈ S, C (k i) * X^i
  have hdeg : P.natDegree ≤ d := by
    exact natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le ..).trans
      ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have ht := Lagrange.eq_interpolate (f := P) (s := S) (v := v)
    (show InjOn v S from Nat.cast_injective.injOn) (by
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      apply coeff_eq_zero_of_natDegree_lt
      simpa [S] using hdeg.trans_lt (by simpa [S] using hj : d < j))
  have hcoeff : P.coeff m = k m := by
    simp [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow,S,d,show m < n+m+1 by omega]
  have hev (i) : P.eval (v i) = (a+(i:ℝ)*b)^d := by
    rw [add_comm,add_pow]
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [k,v]
    ring
  have H := congrArg (fun Q : ℝ[X] => Q.coeff m) ht
  change P.coeff m = _ at H
  simp only [hcoeff,Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,hev] at H
  change _ = ∑ i ∈ S, w i / (d.choose m : ℝ) * (a+(i:ℝ)*b)^d
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  apply (eq_div_iff hc).mpr
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ S) => mul_comm (w i) _),← H]
  dsimp [k,d]
  rw [Nat.add_sub_cancel]
  ring

/-- Powers of linear coordinates on the sphere, with unrestricted pole vector. -/
noncomputable def ridgePower (a : Space) (l : ℕ) : C(UnitSphere,ℝ) :=
  ⟨fun x => ⟪a,(x : Space)⟫^l,(continuous_const.inner continuous_subtype_val).pow _⟩

noncomputable def ridgeSpan : Submodule ℝ C(UnitSphere,ℝ) :=
  Submodule.span ℝ {f | ∃ a l, f = ridgePower a l}

theorem ridge_mem (a : Space) (l : ℕ) : ridgePower a l ∈ ridgeSpan :=
  Submodule.subset_span ⟨a,l,rfl⟩

private theorem product_ridge_mem (a b : Space) (n m : ℕ) :
    ridgePower a n * ridgePower b m ∈ ridgeSpan := by
  obtain ⟨c,hc⟩ := product_polarization n m
  have he : ridgePower a n * ridgePower b m =
      ∑ i ∈ Finset.range (n+m+1), c i • ridgePower (a+(i:ℝ) • b) (n+m) := by
    ext x
    simpa [ridgePower,inner_add_left,real_inner_smul_left] using hc ⟪a,(x:Space)⟫ ⟪b,(x:Space)⟫
  rw [he]
  exact ridgeSpan.sum_mem fun i _ => ridgeSpan.smul_mem (c i) (ridge_mem (a+(i:ℝ) • b) (n+m))

/-- Stone–Weierstrass density of powers of directional coordinates. -/
theorem ridgeSpan_dense : Dense (ridgeSpan : Set C(UnitSphere,ℝ)) := by
  let A : Subalgebra ℝ C(UnitSphere,ℝ) := {
    ridgeSpan with
    algebraMap_mem' := fun r => by
      have hh := ridgeSpan.smul_mem r (ridge_mem 0 0)
      have he : (algebraMap ℝ C(UnitSphere,ℝ)) r = r • ridgePower 0 0 := by
        ext x
        simp [ridgePower]
      exact he ▸ hh
    mul_mem' := fun hf hg => by
      apply LinearMap.BilinMap.apply_apply_mem_of_mem_span ridgeSpan _ _
        (LinearMap.mul ℝ C(UnitSphere,ℝ)) _ _ _ hf hg
      rintro _ ⟨a,n,rfl⟩ _ ⟨b,m,rfl⟩
      exact product_ridge_mem a b n m }
  have hs : A.SeparatesPoints := by
    intro x y hxy
    let a : Space := (x : Space)-(y : Space)
    refine ⟨ridgePower a 1,⟨ridgePower a 1,ridge_mem a 1,rfl⟩,?_⟩
    intro he
    have hz : ⟪a,a⟫ = 0 := by
      change ⟪a,(x:Space)-(y:Space)⟫ = 0
      rw [inner_sub_right]
      simpa [ridgePower,sub_eq_zero] using he
    exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))
  intro f
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hs f

end Lemmata.ThreeSpaceNine
