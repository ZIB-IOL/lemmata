module

public import Lemmata.MinimumSOSBasis.GlobalBasis
public import Lemmata.MinimumSOSBasis.Hardness.Restricted

@[expose] public section

open Finset MvPolynomial

noncomputable section
namespace Lemmata.MinimumSOSBasis

open Hardness Dependency.Complexity Dependency.Complexity.StackTableauEmitter

private lemma term_degree_le {n : ℕ} {row : Row} (hv : ValidTerm n row) :
    (termPolynomial n row).totalDegree ≤ 4 := by
  obtain ⟨a, d, sign, v, _, _, hlength, rfl⟩ := hv
  apply (totalDegree_monomial_le _ _).trans
  change (termExponent n _).degree ≤ 4
  suffices (termExponent n (⟨a,sign⟩ :: ⟨d,true⟩ :: v.map (fun i => ⟨i.val,true⟩))).degree =
      v.length by omega
  simp [termExponent, List.map_map, Function.comp_def, map_list_sum]

private lemma terms_degree_le {n : ℕ} {rows : List Row} (hv : ∀ row ∈ rows, ValidTerm n row) :
    (termsPolynomial n rows).totalDegree ≤ 4 := by
  induction rows with
  | nil => simp [termsPolynomial]
  | cons a rows ih =>
    exact (totalDegree_add _ _).trans (max_le (term_degree_le (hv a (.head _)))
      (ih fun row hr => hv row (.tail _ hr)))

theorem globalSOSBasisLanguage_iff (w : Word) : GlobalSOSBasisLanguage w ↔ SparseGramLanguage w := by
  constructor <;> rintro ⟨n,t,rows,hw,hv,hs⟩ <;> refine ⟨n,t,rows,hw,hv,?_⟩
  · exact (hasSOSBasis_iff_gram (terms_degree_le hv) t).mp hs
  · exact (hasSOSBasis_iff_gram (terms_degree_le hv) t).mpr hs

/-- The attained graph optimum gives the global threshold for every budget,
including thresholds below the number of vertices. -/
theorem graph_global_basis_iff {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    HasSOSBasis (graphPolynomial G) t ↔ n + clusterOptimum G ≤ t := by
  classical
  have hd : (graphPolynomial G).totalDegree ≤ 4 := Finset.sup_le fun a ha =>
    (graphPolynomial_homogeneous G a ha).le
  rw [hasSOSBasis_iff_gram hd, ← optimum_identity G]
  constructor
  · rintro ⟨Q,hQ,hp,ht⟩
    exact Nat.find_min' (gram_exists G) ⟨Q,⟨hQ,hp⟩,ht⟩
  · intro ht
    obtain ⟨Q,⟨hQ,hp⟩,hs⟩ := Nat.find_spec (gram_exists G)
    exact ⟨Q,hQ,hp,hs.trans ht⟩

private lemma graph_isHomogeneous {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphPolynomial G).IsHomogeneous 4 := by
  intro a ha
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact graphPolynomial_homogeneous G a (mem_support_iff.mpr ha)

private lemma graph_totalDegree {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (graphPolynomial G).totalDegree = 4 := by
  apply (graph_isHomogeneous G).totalDegree
  intro hz
  have hc := graph_fourth_coefficient G ⟨0, hn⟩
  simp [coefficient, hz] at hc

private lemma graph_coeff_one_or_two {n : ℕ} (G : SimpleGraph (Fin n)) (a : Exponent n)
    (ha : a ∈ (graphPolynomial G).support) :
    (graphPolynomial G).coeff a = 1 ∨ (graphPolynomial G).coeff a = 2 := by
  classical
  by_cases hv : ∃ i : Fin n, Finsupp.single i 4 = a
  · obtain ⟨i,rfl⟩ := hv
    exact Or.inl (graph_fourth_coefficient G i)
  by_cases he : ∃ p : Pair n, Finsupp.single p.val.1 2 + Finsupp.single p.val.2 2 = a
  · obtain ⟨p,rfl⟩ := he
    have hc := graph_pair_coefficient G p
    split_ifs at hc
    · exact Or.inr hc
    · exact False.elim ((mem_support_iff.mp ha) hc)
  push Not at hv he
  exact False.elim ((mem_support_iff.mp ha) (by simp [graphPolynomial, hv, he]))

private lemma rationalRoot_sq {n : ℕ} {row : Row} (h : IsUnitSquareRow n row) :
    (MvPolynomial.map (Rat.castHom ℝ) (rationalSquareRoot n row)) ^ 2 = termPolynomial n row := by
  obtain ⟨i,j,rfl⟩ := h
  change _ = termPolynomial n (rawArc i.val j.val)
  rw [polynomial_rawArc i j]
  simp [rationalSquareRoot, termExponent, i.isLt, j.isLt, pow_two,
    add_add_add_comm, ← Finsupp.single_add]

private lemma emitted_unit_squares {n : ℕ} (G : SimpleGraph (Fin n)) (rows : List Row)
    (hr : ∀ (M : Type) [AddCommMonoid M] (f : Row → M), rowSum f rows = graphSum f Fin.val G) :
    ∀ row ∈ rows, IsUnitSquareRow n row := by
  classical
  let bad (row : Row) : ℕ := if IsUnitSquareRow n row then 0 else 1
  have hv (i : Fin n) : IsUnitSquareRow n (rawVertex i.val) := ⟨i,i,rfl⟩
  have he (i j : Fin n) : IsUnitSquareRow n (rawArc i.val j.val) := ⟨i,j,rfl⟩
  have hz : (rows.map bad).sum = 0 := (hr ℕ bad).trans (by simp [graphSum, bad, hv, he])
  intro row hrow
  have hb : bad row = 0 := List.sum_eq_zero_iff_forall_eq_nat.mp hz _ (List.mem_map_of_mem hrow)
  simpa [bad] using hb

theorem polynomialProgram_explicit (p : ClauseProgram 1) (bound : NumExpr 1) (w : Word) :
    ExplicitGraphQuartic (SAT.encode ((polynomialProgram p bound).emit w (fun _ => w.length))) := by
  rw [polynomialProgram_emit]
  let B := bound.eval (fun _ => w.length)
  let G := boost (M := boosterCount p B) (emittedGraph p B w (fun _ => w.length))
  let rows := (polynomialBody p bound).emit w (fun _ => w.length)
  have hr : ∀ (M : Type) [AddCommMonoid M] (f : Row → M), rowSum f rows = graphSum f Fin.val G :=
    fun _ _ f => polynomialBody_correct f p bound w w.length
  have hs := emitted_unit_squares G rows hr
  have hn : 0 < outputVariables p B := by
    dsimp [outputVariables, boosterCount]
    omega
  refine ⟨_, outputThreshold p B, rows, G, hn, rfl, hs,
    (hr _ _).trans (graphSum_polynomial G), graph_isHomogeneous G,
    graph_totalDegree G hn, graph_coeff_one_or_two G, ?_⟩
  exact congrArg List.sum (List.map_congr_left fun row hrow => rationalRoot_sq (hs row hrow))

theorem global_reduction_with_squares : ExplicitGlobalSOSBasisHardness := by
  intro L hL
  obtain ⟨p,hp⟩ := CookLevinEmitter.inNP_emitter hL
  obtain ⟨bound,hbound⟩ := exists_bound p
  refine ⟨_, polyTime_emitter (polynomialProgram p bound), fun w => ⟨polynomialProgram_explicit p bound w, ?_⟩⟩
  exact (hp w).trans ((SAT.SAT_encode_iff _).trans
    ((polynomialProgram_reduces p bound hbound w).trans (globalSOSBasisLanguage_iff _).symm))

end Lemmata.MinimumSOSBasis
