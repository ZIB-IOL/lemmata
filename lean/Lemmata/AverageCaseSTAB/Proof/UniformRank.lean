module

public import Lemmata.AverageCaseSTAB.Defs
public import Lemmata.CommonInfoUDISJ.Main

@[expose] public section

/-!
# The uniform model: families with good graphs on many vertex sets

Let `F` be a set of vertices and suppose that for every set `a ⊇ F` the family contains a graph
with vertex set `a` and stability number at most `s`. For subsets `a'` and `b` of the complement
of `F`, the slack of the graph on `F ∪ a'` at the solution `b` is `(1 + ρ) α - |a' ∩ b|` whenever
`a'` and `b` have at most one common element. After a shift of the rows this is the matrix of
unique disjointness on the complement of `F`, shifted by `(1 + ρ) s - 1`, and the bound on the
nonnegative rank of shifts of unique disjointness applies.
-/

namespace Lemmata.AverageCaseSTAB

open Finset Lemmata.ExtendedFormulations

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A set that contains `F` meets a set outside `F` only outside `F`. -/
theorem union_map_inter_map (F : Finset V) (a' b : Finset {x // x ∉ F}) :
    (F ∪ a'.map (Function.Embedding.subtype _)) ∩ b.map (Function.Embedding.subtype _) =
      (a' ∩ b).map (Function.Embedding.subtype _) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨h1 | ⟨hx, h1⟩, ⟨hx', h2⟩⟩
    · exact absurd h1 hx'
    · exact ⟨hx, h1, h2⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨Or.inr ⟨hx, h1⟩, ⟨hx, h2⟩⟩

/-- **Good graphs on all sets that contain `F`.** If the formulation complexity of a problem of
the uniform model is at most `r`, then `2 ^ ((n - |F|) / (8 (1 + ρ) s)) ≤ r + 1`. -/
theorem uniform_rank (𝒢 : Set (VertexGraph V)) (f : VertexGraph V → Finset V → ℝ)
    (hf : IsUniformObjective 𝒢 f) (ρ : ℝ) (hρ : 0 ≤ ρ) (F : Finset V) (s : ℕ) (hs : 1 ≤ s)
    (hgood : ∀ a : Finset V, F ⊆ a → ∃ G ∈ 𝒢, G.1 = a ∧ G.2.indepNum ≤ s) (r : ℕ)
    (hr : fcUniform 𝒢 f ρ ≤ r) :
    (2 : ℝ) ^ (((Fintype.card V : ℝ) - F.card) / (8 * ((1 + ρ) * s))) ≤ (r : ℝ) + 1 := by
  classical
  unfold fcUniform at hr
  rw [(problem_factorization 1 one_ne_zero _ _ _).1] at hr
  have hsound : ∀ G : 𝒢, IsSoundInstance 1 (fun (G : 𝒢) (S : Finset V) => f G.1 S)
      (fun G => (G.1.2.indepNum : ℝ)) G := fun G S => by
    rw [one_mul, one_mul]
    exact (hf G.1 G.2).1 S
  choose g hg𝒢 hg1 hg2 using fun a' : Finset {x // x ∉ F} =>
    hgood (F ∪ a'.map (Function.Embedding.subtype _)) Finset.subset_union_left
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have ht : ∀ a' : Finset {x // x ∉ F},
      0 ≤ (1 + ρ) * ((s : ℝ) - ((g a').2.indepNum : ℝ)) := fun a' =>
    mul_nonneg (by linarith) (sub_nonneg.mpr (by exact_mod_cast hg2 a'))
  -- the matrix of unique disjointness inside the slack matrix
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix (Finset {x // x ∉ F}) (Finset {x // x ∉ F}) ℝ,
      N = fun a' b =>
        (problemSlack 1 (fun (G : 𝒢) (S : Finset V) => f G.1 S)
          (fun G => (1 + ρ) * (G.1.2.indepNum : ℝ)) (fun G => (G.1.2.indepNum : ℝ))).submatrix
            (fun a' => ⟨⟨g a', hg𝒢 a'⟩, hsound _⟩)
            (fun b => b.map (Function.Embedding.subtype _)) a' b +
          (1 + ρ) * ((s : ℝ) - ((g a').2.indepNum : ℝ)) := ⟨_, rfl⟩
  have hN : nonnegRank N ≤ (r : ℕ∞) + 1 := by
    rw [hNdef]
    exact (Lemmata.ExtendedFormulations.Proof.nonnegRank_le_lpRank_add_one _).trans
      (add_le_add_left ((Lemmata.ExtendedFormulations.Proof.lpRank_shift_le _ _ ht).trans
        ((Lemmata.ExtendedFormulations.Proof.lpRank_submatrix_le _ _ _).trans hr)) 1)
  have hNapp : ∀ a' b : Finset {x // x ∉ F}, N a' b =
      (1 + ρ) * ((g a').2.indepNum : ℝ) - f (g a') (b.map (Function.Embedding.subtype _)) +
        (1 + ρ) * ((s : ℝ) - ((g a').2.indepNum : ℝ)) := by
    intro a' b
    rw [hNdef]
    simp only [Matrix.submatrix_apply, problemSlack, one_mul]
  have hentry : ∀ a' b : Finset {x // x ∉ F}, (a' ∩ b).card ≤ 1 →
      N a' b = (1 + ρ) * s - ((a' ∩ b).card : ℝ) := by
    intro a' b hab
    have hinter : ((g a').1 ∩ b.map (Function.Embedding.subtype _)).card = (a' ∩ b).card := by
      rw [hg1 a', union_map_inter_map, Finset.card_map]
    have hval := (hf (g a') (hg𝒢 a')).2.2 (b.map (Function.Embedding.subtype _)) (by
      rw [hinter]
      exact hab)
    rw [hNapp, hval, hinter]
    ring
  have hR : 0 < (1 + ρ) * (s : ℝ) := mul_pos (by linarith) hs0
  by_contra hlt
  rw [not_le] at hlt
  have h := Lemmata.CommonInfoUDISJ.nonnegRank_shifted_udisj N ((1 + ρ) * (s : ℝ)) hR
    (fun a' b => by
      have h1 := (hf (g a') (hg𝒢 a')).1 (b.map (Function.Embedding.subtype _))
      have h2 : (0 : ℝ) ≤ ((g a').2.indepNum : ℝ) := Nat.cast_nonneg _
      rw [hNapp]
      nlinarith [ht a'])
    (fun a' b hab => by
      have e : a' ∩ b = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hab
      rw [hentry a' b (by simp [e]), e]
      simp)
    (fun a' b hab => by
      rw [hentry a' b hab.le, hab]
      simp) (r + 1) (by
        have hc : (Fintype.card {x // x ∉ F} : ℝ) = (Fintype.card V : ℝ) - F.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe,
            Nat.cast_sub (Finset.card_le_univ F)]
        rw [hc]
        push_cast
        exact hlt)
  exact absurd hN (not_le.mpr (by exact_mod_cast h))

end Lemmata.AverageCaseSTAB
