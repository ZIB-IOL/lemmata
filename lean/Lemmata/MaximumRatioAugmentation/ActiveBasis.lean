module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Lean 4.35 port of reusable lemmas from `geoscaling-sidecar/lean/GeometricScaling/` (PolyhedralBasis.lean).
No previous MRA dimension theorem is imported. -/
namespace Lemmata.MaximumRatioAugmentation
open Set Filter
open scoped Topology

/-- A closed set with a nonempty compact linear sublevel set has an extreme
point. Applied to the orthant-confined comparison polyhedron, the linear
functional is the signed coordinate sum. -/
theorem extremePoint_exists_of_compact_sublevel {m : ℕ}
    (P : Set (Fin m → ℝ)) (hclosed : IsClosed P)
    (f : (Fin m → ℝ) →L[ℝ] ℝ) (c : Fin m → ℝ) (hc : c ∈ P)
    (hcompact : IsCompact {x ∈ P | f x ≤ f c}) :
    (P.extremePoints ℝ).Nonempty := by
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn
    (show {x ∈ P | f x ≤ f c}.Nonempty from ⟨c, hc, le_rfl⟩)
    f.continuous.continuousOn
  have hglobal : ∀ y ∈ P, f a ≤ f y := by
    intro y hy
    by_cases h : f y ≤ f c
    · exact hmin ⟨hy, h⟩
    · exact le_trans ha.2 (le_of_lt (lt_of_not_ge h))
  let F := (-f).toExposed P
  have hface : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  have haF : a ∈ F := by
    refine ⟨ha.1, ?_⟩
    intro y hy
    change -f y ≤ -f a
    exact neg_le_neg (hglobal y hy)
  have hsub : F ⊆ {x ∈ P | f x ≤ f c} := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hh := hy.2 c hc
    change -f c ≤ -f y at hh
    linarith
  have hFcompact : IsCompact F :=
    hcompact.of_isClosed_subset (hface.isClosed hclosed) hsub
  obtain ⟨v, hv⟩ := hFcompact.extremePoints_nonempty ⟨a, haF⟩
  exact ⟨v, hface.isExtreme.extremePoints_subset_extremePoints hv⟩

/-- At an extreme point of finitely many closed halfspaces, the common
kernel of the active linear forms is trivial. No active-basis assumption
is used: perturbations in both directions give the contradiction. -/
theorem active_forms_separate_at_extremePoint {m : ℕ} {ι : Type*} [Fintype ι]
    (rows : ι → (Fin m → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (x : Fin m → ℝ)
    (hx : x ∈ ({z | ∀ i, b i ≤ rows i z} : Set (Fin m → ℝ)).extremePoints ℝ)
    (d : Fin m → ℝ) (hd : ∀ i, rows i x = b i → rows i d = 0) :
    d = 0 := by
  have hfeas : ∀ i, b i ≤ rows i x := hx.1
  have heach : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, b i ≤ rows i (x + t • d) := by
    intro i
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases ha : rows i x = b i
    · simp [hd i ha, ha]
    · have hlt : b i < rows i x := lt_of_le_of_ne (hfeas i) (Ne.symm ha)
      have ht : Tendsto (fun t : ℝ => rows i x + t * rows i d)
          (𝓝 0) (𝓝 (rows i x)) := by
        have hcont : Continuous (fun t : ℝ => rows i x + t * rows i d) := by fun_prop
        simpa using hcont.tendsto 0
      exact ht.eventually (eventually_ge_nhds hlt)
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, b i ≤ rows i (x + t • d) :=
    Filter.eventually_all.mpr heach
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hsmall : |ε / 2| < ε := by
    rw [abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  have hp : ∀ i, b i ≤ rows i (x + (ε / 2) • d) :=
    hball (by simpa [Real.dist_eq, abs_div] using hsmall)
  have hn : ∀ i, b i ≤ rows i (x - (ε / 2) • d) := by
    have ht : ∀ i, b i ≤ rows i (x + (-(ε / 2)) • d) :=
      hball (by simpa [Real.dist_eq, abs_div] using hsmall)
    simpa only [neg_smul, ← sub_eq_add_neg] using ht
  have hmid := mem_openSegment_add_sub (𝕜 := ℝ) x ((ε / 2) • d)
  have heq := ((mem_extremePoints.mp hx).2 _ hp _ hn hmid).1
  ext j
  have hj := congrFun heq j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  change d j = 0
  have hz : (ε / 2) * d j = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- The active forms span the full dual space. -/
theorem active_forms_span_at_extremePoint {m : ℕ} {ι : Type*} [Fintype ι]
    (rows : ι → (Fin m → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (x : Fin m → ℝ)
    (hx : x ∈ ({z | ∀ i, b i ≤ rows i z} : Set (Fin m → ℝ)).extremePoints ℝ) :
    Submodule.span ℝ (Set.range (fun i : {i // rows i x = b i} =>
      (rows i.val).toLinearMap)) = ⊤ := by
  apply top_unique
  intro K _
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro d hd
  have hz : d = 0 := active_forms_separate_at_extremePoint rows b x hx d (by
    intro i hi
    exact ((Submodule.mem_iInf _).mp hd) ⟨i, hi⟩)
  change K d = 0
  simp [hz]

/-- Exactly m independent active constraints can be selected. The index
function selects actual rows of the original finite system. -/
theorem independent_active_forms_exist {m : ℕ} {ι : Type*} [Fintype ι]
    (rows : ι → (Fin m → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (x : Fin m → ℝ)
    (hx : x ∈ ({z | ∀ i, b i ≤ rows i z} : Set (Fin m → ℝ)).extremePoints ℝ) :
    ∃ a : Fin m → ι, (∀ j, rows (a j) x = b (a j)) ∧
      LinearIndependent ℝ (fun j => (rows (a j)).toLinearMap) := by
  classical
  let I := {i // rows i x = b i}
  let v : I → Module.Dual ℝ (Fin m → ℝ) := fun i => (rows i.val).toLinearMap
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    active_forms_span_at_extremePoint rows b x hx
  obtain ⟨κ, a, hinj, hsp, hli⟩ := exists_linearIndependent' ℝ v
  letI : Finite κ := Finite.of_injective a hinj
  letI : Fintype κ := Fintype.ofFinite κ
  let basis : Module.Basis κ ℝ (Module.Dual ℝ (Fin m → ℝ)) :=
    Module.Basis.mk hli (by rw [hsp, hspan])
  have hcard : Fintype.card κ = m := by
    have hh := (Module.finrank_eq_card_basis basis).symm
    simpa [Subspace.dual_finrank_eq, Module.finrank_pi] using hh
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (a (e j)).val, fun j => (a (e j)).property, ?_⟩
  exact hli.comp e e.injective

end Lemmata.MaximumRatioAugmentation
