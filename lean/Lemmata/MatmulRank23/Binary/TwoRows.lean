module

public import Lemmata.MatmulRank23.Binary.Multiplier
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module LinearMap

variable {k I A : Type} [Field k]

theorem mem_rows_div {m : A → I → k} {N : Code k I} {x : I → k} :
    x ∈ N / rows m ↔ ∀ i, m i * x ∈ N := by
  refine ⟨fun h i => mem_div.mp h _ (row_mem m i),?_⟩
  intro h
  have he : rows m ≤ N.comap (LinearMap.mulRight k x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact mem_div.mpr (fun _ hm => he hm)

def Covers (m : A → I → k) : Prop := ∀ j, ∃ i, m i j ≠ 0

def liftRows (m : A → I → k) (N : Code k I) :
    (N / rows m : Code k I) →ₗ[k] (A → N) where
  toFun c i := ⟨m i * c.val, mem_rows_div.mp c.property i⟩
  map_add' c d := by ext; simp [mul_add]
  map_smul' t c := by ext; simp [mul_left_comm]

theorem parallel {m : A → I → k} (hm : Covers m) {N : Code k I} (x : A → N)
    (hx : ∀ i j, m i * (x j).val = m j * (x i).val) :
    x ∈ LinearMap.range (liftRows m N) := by
  choose p hp using hm
  let c : I → k := fun j => (x (p j)).val j / m (p j) j
  have he (i : A) : m i * c = (x i).val := by
    funext j
    have hh := congrFun (hx i (p j)) j
    simp only [Pi.mul_apply] at hh
    change m i j * ((x (p j)).val j / m (p j) j) = _
    rw [← mul_div_assoc, hh, mul_comm, mul_div_cancel_right₀ _ (hp j)]
  refine ⟨⟨c,mem_rows_div.mpr fun i => (he i).symm ▸ (x i).property⟩,?_⟩
  exact funext fun i => Subtype.ext (he i)

def wedge (m : Fin 2 → I → k) (N : Code k I) : (Fin 2 → N) →ₗ[k] (I → k) where
  toFun x := m 0 * (x 1).val - m 1 * (x 0).val
  map_add' x y := by ext; simp; ring
  map_smul' t x := by ext; simp; ring

variable [Fintype I]

theorem two_bound {m : Fin 2 → I → k} (hm : Covers m) (N : Code k I) :
    2 * finrank k N + finrank k (perp N / rows m : Code k I) ≤
      Fintype.card I + finrank k (N / rows m : Code k I) := by
  have hk : LinearMap.ker (wedge m N) ≤ LinearMap.range (liftRows m N) := by
    intro x hx
    apply parallel hm
    have he : m 0 * (x 1).val = m 1 * (x 0).val := sub_eq_zero.mp hx
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact he | exact he.symm
  have hr : LinearMap.range (wedge m N) ≤ rows m * N := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (row_mem m 0) (x 1).property)
      (Submodule.mul_mem_mul (row_mem m 1) (x 0).property)
  have he := (wedge m N).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at he
  have := (Submodule.finrank_mono hk).trans (liftRows m N).finrank_range_le
  have := Submodule.finrank_mono hr
  have hh := perp_dim (rows m * N)
  rw [perp_mul] at hh
  omega

end Lemmata.MatmulRank23.Binary.Code
