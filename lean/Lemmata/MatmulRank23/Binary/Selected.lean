module

/- Adapted the double contraction from BinaryMatmulRank42 (Apache-2.0)
to prove the two orientations of the kernel inclusion. -/
public import Lemmata.MatmulRank23.Binary.Rulings

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Finset

/-- After testing the first two slots, the retained coefficients in the
third slot give the matrix product, with the output coordinates transposed. -/
theorem Decomposes.contract_two {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) (x y : Mat n) (k : Fin n × Fin n) :
    (∑ s, eval (a s) x * eval (b s) y * c s k) =
      ∑ j : Fin n, x (k.2, j) * y (j, k.1) := by
  calc
    _ = ∑ j : Fin n × Fin n, (∑ s, eval (a s) x * b s j * c s k) * y j := by
      have hb (s : Fin r) : eval (b s) y = ∑ j, b s j * y j := rfl
      simp only [hb, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp only [h.contract]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      simp [ite_mul]

/-- Disjoint evaluation supports imply that the two test matrices multiply to zero. -/
theorem Decomposes.product_zero_of_disjoint {n r : ℕ} {a b c : Fin r → Mat n}
    (h : Decomposes n r a b c) {x y : Mat n}
    (hd : ∀ s, eval (a s) x = 0 ∨ eval (b s) y = 0) :
    ∀ i k : Fin n, ∑ j : Fin n, x (i, j) * y (j, k) = 0 := by
  intro i k
  rw [← h.contract_two x y (k, i)]
  apply Finset.sum_eq_zero
  intro s _
  rcases hd s with hs | hs <;> simp [hs]


abbrev K (a : Labels) (s : Positions) : Space :=
  LinearMap.ker (rowsOn a s).mulVecLin

theorem mem_K {a : Labels} {s : Positions} {x : Test} :
    x ∈ K a s ↔ ∀ i ∈ s, eval (a i) x = 0 := by
  constructor
  · intro h i hi
    exact congrFun (show (rowsOn a s).mulVecLin x = 0 from h) ⟨i,hi⟩
  · intro h
    change (rowsOn a s).mulVecLin x = 0
    funext i
    exact h i i.property

theorem K_dim (a : Labels) (s : Positions) :
    dim (K a s) + (rowsOn a s).rank = 9 := kernel_dim _

theorem active_compl {a : Labels} {s : Positions} {x : Test} (hx : x ∈ K a s) :
    active a x ⊆ sᶜ := by
  intro i hi
  exact mem_compl.mpr (fun h => (mem_filter.mp hi).2 (mem_K.mp hx i h))

def Adjacent (d : Bool) (a b : Labels) : Prop :=
  ∀ x : Test, K b (active a x) ≤ block d x

variable {a b c : Labels}

theorem Decomposes.forward (h : Decomposes 3 22 a b c) : Adjacent true a b := by
  intro x y hy
  rw [mem_block]
  ext i k
  apply h.product_zero_of_disjoint (x := x) (y := y) _ i k
  intro j
  by_cases hj : eval (a j) x = 0
  · exact Or.inl hj
  exact Or.inr (mem_K.mp hy j (mem_filter.mpr ⟨mem_univ _,hj⟩))

theorem Adjacent.reverse {d : Bool} (h : Adjacent d a b) : Adjacent (!d) b a := by
  intro x y hy
  rw [← block_swap]
  apply h y
  apply mem_K.mpr
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (mem_K.mp hy i (mem_filter.mpr ⟨mem_univ _, hn⟩))

theorem Adjacent.rank_le {d : Bool} (h : Adjacent d a b) (x : Test) :
    3 * rk x ≤ (rowsOn b (active a x)).rank := by
  have hh : dim (K b (active a x)) ≤ dim (block d x) := Submodule.finrank_mono (h x)
  have := block_dim d x
  have := K_dim b (active a x)
  omega

noncomputable def silent (a : Labels) (S : Space) : Positions := by
  classical
  exact univ.filter (fun i => ∀ x ∈ S, eval (a i) x = 0)

theorem mem_silent {S : Space} {i : Fin 22} :
    i ∈ silent a S ↔ ∀ x ∈ S, eval (a i) x = 0 := by
  classical
  simp [silent]

theorem silent_anti {S T : Space} (h : S ≤ T) : silent a T ⊆ silent a S :=
  fun _ hi => mem_silent.mpr fun x hx => mem_silent.mp hi x (h hx)

theorem subset_silent (a : Labels) (s : Positions) : s ⊆ silent a (K a s) :=
  fun _ hi => mem_silent.mpr fun _ hx => mem_K.mp hx _ hi

theorem active_silent {S : Space} {x : Test} (hx : x ∈ S) :
    active a x ⊆ (silent a S)ᶜ :=
  fun _ hi => mem_compl.mpr fun h => (mem_filter.mp hi).2 (mem_silent.mp h x hx)

end Lemmata.MatmulRank23.Binary
