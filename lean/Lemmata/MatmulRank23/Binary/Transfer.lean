module

public import Lemmata.MatmulRank23.Binary.Codes

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I A B : Type} [Field k]

theorem map_dim {V U : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup U] [Module k U] (S : Submodule k V) (f : V →ₗ[k] U) :
    finrank k (S.map f) + finrank k (S ⊓ LinearMap.ker f : Submodule k V) = finrank k S := by
  have hh := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq S,
    Submodule.map_comap_eq, Submodule.range_subtype] at hh
  exact hh

def rows (m : A → I → k) : Code k I := Submodule.span k (Set.range m)

theorem row_mem (m : A → I → k) (i : A) : m i ∈ rows m :=
  Submodule.subset_span (Set.mem_range_self i)

theorem mul_rows_le {m : A → I → k} {D E : Code k I}
    (h : ∀ i, ∀ c ∈ D, m i * c ∈ E) : rows m * D ≤ E := by
  rw [← Submodule.le_div_iff_mul_le, rows, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  apply mem_div.mpr
  intro c hc
  rw [mul_comm]
  exact h i c hc

variable [Fintype I]

/-- Pair a word with all products of one row from each family. -/
def readout (m : A → I → k) (w : B → I → k) : (I → k) →ₗ[k] (A → B → k) where
  toFun x i j := (m i * w j) ⬝ᵥ x
  map_add' x y := by ext; simp [dotProduct_add]
  map_smul' t x := by ext; simp [dotProduct_smul]

theorem perp_le_ker_readout (m : A → I → k) (w : B → I → k) :
    perp (rows m * rows w) ≤ LinearMap.ker (readout m w) := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  funext i j
  exact hx _ (Submodule.mul_mem_mul (row_mem m i) (row_mem w j))

/-- The tangent identities imply that the image of the multiplier products
under the physical readout lies in the image of the constrained word space. -/
theorem transfer {m dm : A → I → k} {w v : B → I → k} {N Q : Code k I}
    (ht : ∀ x ∈ N, ∀ i j, (dm i * w j) ⬝ᵥ x = (m i * v j) ⬝ᵥ x)
    (hq : ∀ x ∈ N, ∀ i, ∀ q ∈ Q, (dm i * q) ⬝ᵥ x = 0) :
    (rows m * (N / rows m)).map (readout m v) ≤
      (perp (rows m * Q)).map (readout m w) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply mul_rows_le
  intro i c hc
  rw [mem_div] at hc
  refine ⟨dm i * c,?_,?_⟩
  · change dm i * c ∈ perp (rows m * Q)
    rw [perp_mul, mem_div]
    intro a ha q hq'
    change q ⬝ᵥ (a * (dm i * c)) = 0
    simpa [dotProduct, mul_comm, mul_assoc, mul_left_comm] using hq (a*c) (hc a ha) i q hq'
  · funext j l
    change (m j * w l) ⬝ᵥ (dm i * c) = (m j * v l) ⬝ᵥ (m i * c)
    simpa [dotProduct, mul_comm, mul_assoc, mul_left_comm] using
      ht (m j * c) (hc _ (row_mem m j)) i l

end Lemmata.MatmulRank23.Binary.Code
